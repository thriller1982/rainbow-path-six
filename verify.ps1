[CmdletBinding()]
param([switch]$Clean, [string]$LeanSetup, [ValidateRange(1,8)][int]$Jobs=8, [ValidateRange(60,7200)][int]$ModuleTimeoutSec=1800)
$ErrorActionPreference='Stop'
$root=$PSScriptRoot
if(-not $LeanSetup){$LeanSetup=Join-Path (Split-Path -Parent $root) 'Enter-Lean.ps1'}
if(Test-Path -LiteralPath $LeanSetup){. $LeanSetup}
$lean=(Get-Command lean -CommandType Application -ErrorAction Stop | Select-Object -First 1).Source
$version=& $lean --version
if($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.14\.0(?:,|\s)'){throw "Need Lean 4.14.0, got $version"}
Write-Host $version
$src=Join-Path $root 'RainbowSix'
$auditFile=Join-Path $root 'Audit.lean'
$log=Join-Path $root '.build-logs'
foreach($d in @($root,$src,$log)){
 if((Test-Path -LiteralPath $d) -and ((Get-Item -LiteralPath $d).Attributes -band [IO.FileAttributes]::ReparsePoint)){
   throw "Source or build directory is a reparse point: $d"
 }
}
[void][IO.Directory]::CreateDirectory($log)

function Wait-LeanSlot {
 for($i=0;$i -lt 120;$i++){
  if(-not (Get-Process lean -ErrorAction SilentlyContinue)){return}
  if($i -eq 0){Write-Host 'Waiting for existing Lean; no processes will be terminated.'}
  Start-Sleep -Seconds 1
 }
 throw 'Lean still in use after 120 seconds; retry after the other job completes.'
}

$peaks=[Collections.Generic.List[string]]::new()
$active=@{}
$stats=@{maxActive=0; sharedPeak=0L}
$utf8=[Text.UTF8Encoding]::new($false)
$timer=[Diagnostics.Stopwatch]::StartNew()
function Start-LocalLean([string]$Label,[string[]]$Arguments){
 $cfg=[Diagnostics.ProcessStartInfo]::new($lean)
 $cfg.WorkingDirectory=$root; $cfg.UseShellExecute=$false; $cfg.CreateNoWindow=$true
 $cfg.RedirectStandardOutput=$true; $cfg.RedirectStandardError=$true
 foreach($a in (@('-j1','-M1536','--trust=0') + $Arguments)){[void]$cfg.ArgumentList.Add($a)}
 $proc=[Diagnostics.Process]::Start($cfg)
 $watch=[Diagnostics.Stopwatch]::StartNew()
 $entry=[pscustomobject]@{Label=$Label;Proc=$proc;Watch=$watch;Peak=0L;TimedOut=$false;
   Out=$proc.StandardOutput.ReadToEndAsync();Err=$proc.StandardError.ReadToEndAsync()}
 $active[$Label]=$entry
 $stats.maxActive=[Math]::Max($stats.maxActive,$active.Count)
 Write-Host ('BEGIN {0} {1:u} pid={2} active={3}' -f $Label,(Get-Date).ToUniversalTime(),$proc.Id,$active.Count)
}
function Update-LocalLean {
 [long]$current=0
 foreach($e in $active.Values){
  try {
   $e.Proc.Refresh()
   $e.Peak=[Math]::Max($e.Peak,$e.Proc.PeakWorkingSet64)
   if(-not $e.Proc.HasExited){$current+=$e.Proc.WorkingSet64}
  } catch {}
  if($e.Watch.Elapsed.TotalSeconds -gt $ModuleTimeoutSec -and -not $e.Proc.HasExited){
   $e.TimedOut=$true
   $e.Proc.Kill()
  }
 }
 $stats.sharedPeak=[Math]::Max($stats.sharedPeak,$current)
}
function Finish-LocalLean([string]$Label){
 $e=$active[$Label]
 try {
  $e.Proc.WaitForExit()
  $e.Watch.Stop()
  try{$e.Peak=[Math]::Max($e.Peak,$e.Proc.PeakWorkingSet64)}catch{}
  $out=$e.Out.GetAwaiter().GetResult()
  $err=$e.Err.GetAwaiter().GetResult()
  $mib=[Math]::Round($e.Peak/1MB,2)
  $seconds=[Math]::Round($e.Watch.Elapsed.TotalSeconds,2)
  $peaks.Add("$Label exit=$($e.Proc.ExitCode) peakWorkingSetMiB=$mib seconds=$seconds")
  [IO.File]::WriteAllLines((Join-Path $log 'peaks.txt'),$peaks,$utf8)
  [IO.File]::WriteAllText((Join-Path $log "$Label.txt"),$out+$err,$utf8)
  if($out){Write-Host $out.TrimEnd()}
  if($err){Write-Host $err.TrimEnd()}
  if($e.TimedOut){throw "Module $Label exceeded ${ModuleTimeoutSec}s."}
  if($e.Proc.ExitCode -ne 0){throw "$Label failed: $($e.Proc.ExitCode)"}
  Write-Host "$Label OK (peak $mib MiB; ${seconds}s)"
  return $out
 }finally{
  $active.Remove($Label)
  $e.Proc.Dispose()
 }
}

$buildMutex=[Threading.Mutex]::new($false,'Local\RainbowSixLeanBuild')
$locked=$false
$oldPath=$env:LEAN_PATH
Push-Location -LiteralPath $root
try {
 try {$locked=$buildMutex.WaitOne([TimeSpan]::FromMinutes(10))}
 catch [Threading.AbandonedMutexException] {$locked=$true}
 if(-not $locked){throw 'Another RainbowSix build holds the local build lock.'}
 $env:LEAN_PATH=$root
 foreach($f in @('peaks.txt','parallel-summary.json')){
  $p=Join-Path $log $f
  if(Test-Path -LiteralPath $p){Remove-Item -LiteralPath $p -Force}
 }
 Write-Host "BUILD: up to $Jobs Lean workers, each -j1 -M1536 --trust=0"
 $items=@(Get-ChildItem -LiteralPath $src -Filter '*.lean' -File | Sort-Object Name)
 $sources=@($items | ForEach-Object {$_.FullName})+@($auditFile)
 if(-not $items.Count){throw 'No Lean modules found'}
 if(Get-ChildItem -LiteralPath $root -Filter '*.lean' -File | Where-Object {$_.Name -ne 'Audit.lean'}){throw 'Unexpected top-level Lean file'}
 $bad=@(Select-String -LiteralPath $sources -Pattern '\b(sorry|admit|axiom|native_decide|unsafe|partial|Mathlib)\b')
 if($bad.Count){throw "Forbidden source token: $bad"}
 $available=@{}
 foreach($item in $items){$available[$item.BaseName]=$item.FullName}
 $deps=@{}
 foreach($item in $items+@(Get-Item -LiteralPath $auditFile)){
  $mydeps=@()
  foreach($line in @(Select-String -LiteralPath $item.FullName -Pattern '^\s*import\b')){
   if($line.Line -match '^\s*import\s+Init\s*$'){continue}
   if($line.Line -notmatch '^\s*import\s+RainbowSix\.([A-Za-z0-9]+)\s*$' -or -not $available.ContainsKey($Matches[1])){
    throw "Import outside whitelist: $($line.Line)"
   }
   $mydeps+=@($Matches[1])
  }
  $deps[$item.BaseName]=$mydeps
 }
 $seen=@{}
 $ordered=[Collections.Generic.List[string]]::new()
 function Visit([string]$m){
  if($seen[$m] -eq 'done'){return}
  if($seen[$m] -eq 'visiting'){throw "Dependency cycle at $m"}
  $seen[$m]='visiting'
  foreach($requirement in $deps[$m]){Visit $requirement}
  $ordered.Add($m); $seen[$m]='done'
 }
 foreach($item in $items){Visit $item.BaseName}
 Wait-LeanSlot
 if($Clean){
  foreach($m in $ordered){
   foreach($ext in @('olean','ilean')){
    $o=Join-Path $src "$m.$ext"
    if(Test-Path -LiteralPath $o){Remove-Item -LiteralPath $o -Force}
   }
  }
 }

 $pending=[Collections.Generic.HashSet[string]]::new([StringComparer]::OrdinalIgnoreCase)
 $complete=[Collections.Generic.HashSet[string]]::new([StringComparer]::OrdinalIgnoreCase)
 # Largest ready shards first, so they do not form the tail of the run.
 $priority=@($items | Sort-Object -Property @{Expression='Length';Descending=$true}, Name | ForEach-Object {$_.BaseName})
 foreach($m in $ordered){[void]$pending.Add($m)}
 while($pending.Count -or $active.Count){
  Update-LocalLean
  foreach($m in @($active.Keys)){
   if($active[$m].Proc.HasExited){
    [void](Finish-LocalLean $m)
    [void]$complete.Add($m)
   }
  }
  foreach($m in $priority){
   if($active.Count -ge $Jobs){break}
   if(-not $pending.Contains($m)){continue}
   $ready=$true
   foreach($dep in $deps[$m]){if(-not $complete.Contains($dep)){$ready=$false;break}}
   if($ready){
    Start-LocalLean $m @('-o',"RainbowSix/$m.olean","RainbowSix/$m.lean")
    [void]$pending.Remove($m)
   }
  }
  if($pending.Count -and -not $active.Count){throw 'No runnable modules remain.'}
  if($active.Count){Start-Sleep -Milliseconds 125}
 }
 Start-LocalLean 'Audit' @('Audit.lean')
 do {Update-LocalLean; Start-Sleep -Milliseconds 100} until ($active['Audit'].Proc.HasExited)
 $result=Finish-LocalLean 'Audit'
 
 $lines=@($result.Trim() -split '\r?\n' | Where-Object {$_})
 $expected=@(Select-String -LiteralPath $auditFile -Pattern '^#print axioms ').Count
 if($lines.Count -ne $expected){throw "Unexpected audit length: $($lines.Count); expected $expected"}
 foreach($line in $lines){
  if($line -notmatch "^'[^']+' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\])$"){
   throw "Unapproved dependency: $line"
  }
 }
 $summary=[ordered]@{
  modules=$ordered.Count; audits=$expected; workers=$stats.maxActive
  perWorkerLimitMiB=1536; maxSampledCombinedWorkingSetMiB=[Math]::Round($stats.sharedPeak/1MB,2)
  seconds=[Math]::Round($timer.Elapsed.TotalSeconds,2)
 }
 [IO.File]::WriteAllText((Join-Path $log 'parallel-summary.json'),($summary | ConvertTo-Json),$utf8)
 Write-Host "PASS: $($ordered.Count) Lean modules; $expected audited declarations."
} finally {
 foreach($e in @($active.Values)){
  try{if(-not $e.Proc.HasExited){$e.Proc.Kill();$e.Proc.WaitForExit()}}catch{}
  $e.Proc.Dispose()
 }
 $env:LEAN_PATH=$oldPath
 Pop-Location
 if($locked){$buildMutex.ReleaseMutex()}
 $buildMutex.Dispose()
}
