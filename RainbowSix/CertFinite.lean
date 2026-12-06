import RainbowSix.CertC6045
import RainbowSix.CertC6120
import RainbowSix.CertC12045
import RainbowSix.CertC12120
import RainbowSix.CertC5045
import RainbowSix.CertC5120
import RainbowSix.CertC20045
import RainbowSix.CertC20120
import RainbowSix.CertD5041
import RainbowSix.CertD5042
import RainbowSix.CertD5043
import RainbowSix.CertD5121
import RainbowSix.CertD5122
import RainbowSix.CertD5123
import RainbowSix.CertD6041
import RainbowSix.CertD6042
import RainbowSix.CertD6043
import RainbowSix.CertD6121
import RainbowSix.CertD6122
import RainbowSix.CertD6123
import RainbowSix.CertD12041
import RainbowSix.CertD12042
import RainbowSix.CertD12043
import RainbowSix.CertD12121
import RainbowSix.CertD12122
import RainbowSix.CertD12123
import RainbowSix.CertD20041
import RainbowSix.CertD20042
import RainbowSix.CertD20043
import RainbowSix.CertD20121
import RainbowSix.CertD20122
import RainbowSix.CertD20123
import RainbowSix.CertD5031
import RainbowSix.CertD5032
import RainbowSix.CertD5132
import RainbowSix.CertD5133
import RainbowSix.CertD6031
import RainbowSix.CertD6032
import RainbowSix.CertD6132
import RainbowSix.CertD6133
import RainbowSix.CertD12031
import RainbowSix.CertD12032
import RainbowSix.CertD12132
import RainbowSix.CertD12133
import RainbowSix.CertD12033
import RainbowSix.CertD12131
import RainbowSix.CertD5033
import RainbowSix.CertD5131
import RainbowSix.CertD6033
import RainbowSix.CertD6131
import RainbowSix.CertD20031
import RainbowSix.CertD20032
import RainbowSix.CertD20132
import RainbowSix.CertD20133
import RainbowSix.CertD20033
import RainbowSix.CertD20131

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem cExtreme_checked {w : Nat} {rev : Bool} {i j : Nat}
    (hw : w∈tailEnds) (_hi : i∈innerIndices rev)
    (he : (rev=false ∧ i=4 ∧ j=5) ∨ (rev=true ∧ i=2 ∧ j=0)) :
    oppositePlan (seven w rev) (sevenRoute w rev) i (cPlan w rev i j) = false := by
  simp only [tailEnds,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> rcases he with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact c5045
  · exact c5120
  · exact c6045
  · exact c6120
  · exact c12045
  · exact c12120
  · exact c20045
  · exact c20120

theorem dRoot_checked {w : Nat} {rev : Bool} {i j : Nat}
    (hw : w∈tailEnds) (hi : i∈innerIndices rev) (hj1 : 1≤j) (hj3 : j≤3) :
    fillStar w (starColors rev) (seven w rev)
      (fun s => oppositePlan s (sevenRoute w rev) i (dPlan w rev i j)) = false := by
  have hj : j=1 ∨ j=2 ∨ j=3 := by omega
  simp only [tailEnds,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> cases rev <;>
    simp [innerIndices] at hi <;> rcases hi with rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact d5031
  · exact d5032
  · exact d5033
  · exact d5041
  · exact d5042
  · exact d5043
  · exact d5121
  · exact d5122
  · exact d5123
  · exact d5131
  · exact d5132
  · exact d5133
  · exact d6031
  · exact d6032
  · exact d6033
  · exact d6041
  · exact d6042
  · exact d6043
  · exact d6121
  · exact d6122
  · exact d6123
  · exact d6131
  · exact d6132
  · exact d6133
  · exact d12031
  · exact d12032
  · exact d12033
  · exact d12041
  · exact d12042
  · exact d12043
  · exact d12121
  · exact d12122
  · exact d12123
  · exact d12131
  · exact d12132
  · exact d12133
  · exact d20031
  · exact d20032
  · exact d20033
  · exact d20041
  · exact d20042
  · exact d20043
  · exact d20121
  · exact d20122
  · exact d20123
  · exact d20131
  · exact d20132
  · exact d20133

end RainbowSix.Cert
