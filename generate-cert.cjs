'use strict';
/* Candidate enumeration produces only proof data. Every raw move list,
 * rejected-path certificate, state transition and root is verified in Lean. */
const fs = require('node:fs');
const path = require('node:path');
const out = path.join(__dirname, 'RainbowSix');
const smoke = process.argv.includes('--smoke');
const only = process.argv.find(s => s.startsWith('--only='))?.slice(7);
const threshold = 330;


const route=(w,r)=>r?[w,4,0,1,3,2,0,8].reverse():[w,4,0,1,3,2,0,8];
function st(w,r){let p=route(w,r);return {E:p.slice(1).map((v,i)=>[p[i],v,i]),A:w===20?5:4,K:7}}
function add(s,u,d,c){return {E:[[u,u^(1<<d),c],...s.E],A:Math.max(s.A,d+1),K:Math.max(s.K,c+1)}}
function adj(s){
 const g=new Map();
 for(let i=0;i<s.E.length;i++){
  const [a,b,c]=s.E[i];
  if(!g.has(a))g.set(a,[]);
  if(!g.has(b))g.set(b,[]);
  g.get(a).push([b,c,i]);
  g.get(b).push([a,c,i]);
 }
 return g;
}
function has6(g,u,v,c){
 const seen=[u,v];
 const steps=[];
 function go(x,y,rem,cs,left){
  if(!rem)return {split:left?5:steps.split,steps:steps.slice()};
  if(left){steps.split=steps.length;const z=go(y,x,rem,cs,false);if(z)return z;}
  for(const [w,d,i] of g.get(x)||[]){
   if(cs>>d&1||seen.includes(w))continue;
   seen.push(w);steps.push(i);
   const v=go(w,y,rem-1,cs|1<<d,left);
   steps.pop();seen.pop();
   if(v)return v;
  }
  return null;
 }
 return go(u,v,5,1<<c,true);
}
function options(s,u,b,back,used,stats){
 const g=adj(s),out=[];
 const L=g.get(u)||[];
 for(let d=0;d<=s.A;d++){
  const v=u^(1<<d),old=L.find(([x])=>x===v);
  function opt(c){return !(used>>c&1)&&(c>=7||(back?c<b:b<c))}
  if(old){if(opt(old[1]))out.push([d,old[1],false,null]);continue}
  for(let c=0;c<=s.K;c++){
   if(!opt(c)||L.some(x=>x[1]===c)||(g.get(v)||[]).some(x=>x[1]===c))continue;
   const path=has6(g,u,v,c);
   if(stats)stats.attempt++;
   out.push([d,c,true,path]);
  }
 }
 return out;
}
function stars(w,r){
 const ans=[];
 function go(s,cs){if(cs.length===0){ans.push(s);return;}
 const g=adj(s),L=g.get(w)||[],c=cs[0];
 for(let d=0;d<=s.A;d++){
  const v=w^(1<<d);
  if(L.some(x=>x[0]===v||x[1]===c)||(g.get(v)||[]).some(x=>x[1]===c)||has6(g,w,v,c))continue;
  go(add(s,w,d,c),cs.slice(1));
 }}
 go(st(w,r),r?[2,3,5]:[1,3,4]);return ans;
}
function plans(j,k){
 if(!j)return [Array(k).fill(false)];
 if(!k)return [Array(j).fill(true)];
 return [...plans(j-1,k).map(x=>[true,...x]),...plans(j,k-1).map(x=>[false,...x])];
}
function run(S,w,r,i,pl,lim){
 const p=route(w,r),res={nodes:0,attempt:0,sol:0};
 function go(s,x,b,y,f,used,pt){
  if(res.nodes>lim)return;
  res.nodes++;
  if(pt===pl.length){res.sol++;return;}
  const back=pl[pt],u=back?x:y,B=back?b:f;
  for(const[d,c,fresh,path] of options(s,u,B,back,used,res)){
   if(path)continue;
   const next=u^(1<<d),t=fresh?add(s,u,d,c):s,bit=used|1<<c,o=c>=7?B:c;
   if(back)go(t,next,o,y,f,bit,pt+1);
   else go(t,x,b,next,o,bit,pt+1);
  }
 }
 for(const s of S)go(s,p[i+1],i,p[i],i,1<<i,0);
 return res;
}

const plansChecked = [{"D":false,"w":6,"r":false,"i":4,"j":5,"plan":[true,true,true,true,true],"nodes":551,"attempt":4154,"sol":0},{"D":false,"w":6,"r":true,"i":2,"j":0,"plan":[false,false,false,false,false],"nodes":551,"attempt":4154,"sol":0},{"D":false,"w":12,"r":false,"i":4,"j":5,"plan":[true,true,true,true,true],"nodes":705,"attempt":5262,"sol":0},{"D":false,"w":12,"r":true,"i":2,"j":0,"plan":[false,false,false,false,false],"nodes":705,"attempt":5262,"sol":0},{"D":false,"w":5,"r":false,"i":4,"j":5,"plan":[true,true,true,true,true],"nodes":722,"attempt":5360,"sol":0},{"D":false,"w":5,"r":true,"i":2,"j":0,"plan":[false,false,false,false,false],"nodes":722,"attempt":5360,"sol":0},{"D":false,"w":20,"r":false,"i":4,"j":5,"plan":[true,true,true,true,true],"nodes":1406,"attempt":12047,"sol":0},{"D":false,"w":20,"r":true,"i":2,"j":0,"plan":[false,false,false,false,false],"nodes":1406,"attempt":12047,"sol":0},{"D":true,"w":5,"r":false,"i":4,"j":1,"plan":[false,true,false,false],"nodes":20,"attempt":261,"sol":0},{"D":true,"w":5,"r":false,"i":4,"j":2,"plan":[false,true,true,false],"nodes":20,"attempt":261,"sol":0},{"D":true,"w":5,"r":false,"i":4,"j":3,"plan":[false,true,true,true],"nodes":20,"attempt":261,"sol":0},{"D":true,"w":5,"r":true,"i":2,"j":1,"plan":[true,false,false,false],"nodes":20,"attempt":261,"sol":0},{"D":true,"w":5,"r":true,"i":2,"j":2,"plan":[true,true,false,false],"nodes":20,"attempt":261,"sol":0},{"D":true,"w":5,"r":true,"i":2,"j":3,"plan":[true,true,true,false],"nodes":20,"attempt":261,"sol":0},{"D":true,"w":6,"r":false,"i":4,"j":1,"plan":[false,true,false,false],"nodes":20,"attempt":261,"sol":0},{"D":true,"w":6,"r":false,"i":4,"j":2,"plan":[false,true,true,false],"nodes":20,"attempt":261,"sol":0},{"D":true,"w":6,"r":false,"i":4,"j":3,"plan":[false,true,true,true],"nodes":20,"attempt":261,"sol":0},{"D":true,"w":6,"r":true,"i":2,"j":1,"plan":[true,false,false,false],"nodes":20,"attempt":261,"sol":0},{"D":true,"w":6,"r":true,"i":2,"j":2,"plan":[true,true,false,false],"nodes":20,"attempt":261,"sol":0},{"D":true,"w":6,"r":true,"i":2,"j":3,"plan":[true,true,true,false],"nodes":20,"attempt":261,"sol":0},{"D":true,"w":12,"r":false,"i":4,"j":1,"plan":[false,true,false,false],"nodes":27,"attempt":342,"sol":0},{"D":true,"w":12,"r":false,"i":4,"j":2,"plan":[false,true,true,false],"nodes":27,"attempt":342,"sol":0},{"D":true,"w":12,"r":false,"i":4,"j":3,"plan":[false,true,true,true],"nodes":27,"attempt":342,"sol":0},{"D":true,"w":12,"r":true,"i":2,"j":1,"plan":[true,false,false,false],"nodes":27,"attempt":342,"sol":0},{"D":true,"w":12,"r":true,"i":2,"j":2,"plan":[true,true,false,false],"nodes":27,"attempt":342,"sol":0},{"D":true,"w":12,"r":true,"i":2,"j":3,"plan":[true,true,true,false],"nodes":27,"attempt":342,"sol":0},{"D":true,"w":20,"r":false,"i":4,"j":1,"plan":[false,true,false,false],"nodes":73,"attempt":1065,"sol":0},{"D":true,"w":20,"r":false,"i":4,"j":2,"plan":[false,true,true,false],"nodes":73,"attempt":1065,"sol":0},{"D":true,"w":20,"r":false,"i":4,"j":3,"plan":[false,true,true,true],"nodes":73,"attempt":1065,"sol":0},{"D":true,"w":20,"r":true,"i":2,"j":1,"plan":[true,false,false,false],"nodes":73,"attempt":1065,"sol":0},{"D":true,"w":20,"r":true,"i":2,"j":2,"plan":[true,true,false,false],"nodes":73,"attempt":1065,"sol":0},{"D":true,"w":20,"r":true,"i":2,"j":3,"plan":[true,true,true,false],"nodes":73,"attempt":1065,"sol":0},{"D":true,"w":5,"r":false,"i":3,"j":1,"plan":[false,false,true,false],"nodes":154,"attempt":1938,"sol":0},{"D":true,"w":5,"r":false,"i":3,"j":2,"plan":[false,false,true,true],"nodes":154,"attempt":1938,"sol":0},{"D":true,"w":5,"r":true,"i":3,"j":2,"plan":[true,true,false,false],"nodes":154,"attempt":1938,"sol":0},{"D":true,"w":5,"r":true,"i":3,"j":3,"plan":[true,true,true,false],"nodes":154,"attempt":1938,"sol":0},{"D":true,"w":6,"r":false,"i":3,"j":1,"plan":[false,false,true,false],"nodes":167,"attempt":2513,"sol":0},{"D":true,"w":6,"r":false,"i":3,"j":2,"plan":[false,false,true,true],"nodes":167,"attempt":2513,"sol":0},{"D":true,"w":6,"r":true,"i":3,"j":2,"plan":[true,true,false,false],"nodes":167,"attempt":2513,"sol":0},{"D":true,"w":6,"r":true,"i":3,"j":3,"plan":[true,true,true,false],"nodes":167,"attempt":2513,"sol":0},{"D":true,"w":12,"r":false,"i":3,"j":1,"plan":[false,false,true,false],"nodes":255,"attempt":3587,"sol":0},{"D":true,"w":12,"r":false,"i":3,"j":2,"plan":[false,false,true,true],"nodes":255,"attempt":3587,"sol":0},{"D":true,"w":12,"r":true,"i":3,"j":2,"plan":[true,true,false,false],"nodes":255,"attempt":3587,"sol":0},{"D":true,"w":12,"r":true,"i":3,"j":3,"plan":[true,true,true,false],"nodes":255,"attempt":3587,"sol":0},{"D":true,"w":12,"r":false,"i":3,"j":3,"plan":[true,true,true,false],"nodes":1212,"attempt":10267,"sol":0},{"D":true,"w":12,"r":true,"i":3,"j":1,"plan":[false,false,false,true],"nodes":1212,"attempt":10267,"sol":0},{"D":true,"w":5,"r":false,"i":3,"j":3,"plan":[true,true,true,false],"nodes":1437,"attempt":11927,"sol":0},{"D":true,"w":5,"r":true,"i":3,"j":1,"plan":[false,false,false,true],"nodes":1437,"attempt":11927,"sol":0},{"D":true,"w":6,"r":false,"i":3,"j":3,"plan":[true,true,true,false],"nodes":1437,"attempt":11927,"sol":0},{"D":true,"w":6,"r":true,"i":3,"j":1,"plan":[false,false,false,true],"nodes":1437,"attempt":11927,"sol":0},{"D":true,"w":20,"r":false,"i":3,"j":1,"plan":[false,false,true,false],"nodes":783,"attempt":12239,"sol":0},{"D":true,"w":20,"r":false,"i":3,"j":2,"plan":[false,false,true,true],"nodes":783,"attempt":12239,"sol":0},{"D":true,"w":20,"r":true,"i":3,"j":2,"plan":[true,true,false,false],"nodes":783,"attempt":12239,"sol":0},{"D":true,"w":20,"r":true,"i":3,"j":3,"plan":[true,true,true,false],"nodes":783,"attempt":12239,"sol":0},{"D":true,"w":20,"r":false,"i":3,"j":3,"plan":[true,true,true,false],"nodes":7362,"attempt":64413,"sol":0},{"D":true,"w":20,"r":true,"i":3,"j":1,"plan":[false,false,false,true],"nodes":7362,"attempt":64413,"sol":0}];

function litState(s){
 return '⟨['+s.E.map(e=>'⟨'+e.join(',')+'⟩').join(',')+'],'+s.A+','+s.K+'⟩';
}
function litList(l){return '['+l.join(',')+']'}
function usedList(m){const r=[];for(let i=0;m>>i;i++)if(m>>i&1)r.push(i);return r;}
function goal(s,x,b,y,f,used,usedMask,pl){
 if(!pl.length)throw Error('survivor: '+JSON.stringify({s,x,b,y,f,used,pl}));
 const back=pl[0],u=back?x:y,B=back?b:f,next=pl.slice(1);
 const node={s,x,b,y,f,used,pl,back,u,B,count:0,depth:pl.length};
 const entries=options(s,u,B,back,usedMask).map(([d,c,fresh,path])=>{
   const enc=path?path.split+8*path.steps.reduce((a,j,i)=>a+j*16**i,0):null;
   if(enc!==null){node.count++;return {d,c,fresh,enc};}
   const v=u^(1<<d),t=fresh?add(s,u,d,c):s,bit=usedMask|1<<c,o=c>=7?B:c;
   const ch=back?goal(t,v,o,y,f,[c,...used],bit,next):goal(t,x,b,v,o,[c,...used],bit,next);
   node.count+=1+ch.count;
   return {d,c,fresh,ch};
 });
 return {...node,entries};
}
function root(s,w,r,i,pl){
 const p=route(w,r);
 return goal(s,p[i+1],i,p[i],i,[i],1<<i,pl);
}
function packed(n){
 return '.node ['+n.entries.map(e=>e.ch?packed(e.ch):'.reject '+e.enc).join(',\n')+']';
}
let funcs, count, chunks, nodes;
function reset(){funcs=[];count=0;chunks=0;nodes=0}
function emit(n){
 const id='n'+count++;
 const nm='p'+id;
 const prefix=litList(n.pl)+' '+id+' '+[n.x,n.b,n.y,n.f].join(' ')+' '+litList(n.used);
 const base='private def '+id+' : State := '+litState(n.s)+'\n';
 nodes++;
 if(n.count<=threshold){
   chunks++;
   funcs.push(base+'private def t'+id+' : Tree :=\n  '+packed(n)+'\n'
             +'private theorem '+nm+' : finish '+prefix+' = false :=\n'
             +'  verify_sound '+prefix+' t'+id+' (by rfl)\n');
   return nm;
 }
 const exits=n.entries.map(e=> e.ch ? emit(e.ch) : 'no');
 const mv='fastMoves '+n.back+' '+id+' '+n.u+' '+n.B+' '+litList(n.used);
 const list='['+n.entries.map(e=>'⟨'+e.d+','+e.c+','+e.fresh+'⟩').join(',')+']';
 const proof=base+'private theorem '+nm+' : finish '+prefix+' = false := by\n'
      +'  apply step_failure '+n.back+' '+id+' '+n.u+' '+n.B+' '+litList(n.used)+'\n'
      +'  intro m hm hf\n'
      +'  have hm2 : m ∈ '+mv+' := by rwa [fastMoves_eq]\n'
      +'  have exactMoves : '+mv+' = '+list+' := by rfl\n'
      +'  rw [exactMoves] at hm2\n'
      +'  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm2\n'
      +(exits.length===1?'  subst m\n':'  rcases hm2 with '+exits.map(()=>'rfl').join(' | ')+'\n')
      +exits.map((child,i)=>{
        const indent = exits.length===1?'  ':'  · ';
        const e=n.entries[i];
        if(child!=='no')return indent+'exact '+child+'\n';
        return indent+'have no := false_feasible_of_reject '+id+' '+n.u+' ⟨'+e.d+','+e.c+',true⟩ '+e.enc+' rfl rfl\n'
             +(exits.length===1?'  ':'    ')+'rw [no] at hf\n'+(exits.length===1?'  ':'    ')+'contradiction\n';
      }).join('');
 funcs.push(proof);
 return nm;
}
function moduleText(deps){
 return deps.map(n=>'import RainbowSix.'+n).join('\n')+'\n\nnamespace RainbowSix.Cert\nopen RainbowSix.Check\n\n'
       +'set_option maxRecDepth 8192\nset_option maxHeartbeats 0\n\n'+funcs.join('\n')
       +'\nend RainbowSix.Cert\n';
}
function put(module,contents){
 if(!/^[A-Za-z0-9]+$/.test(module))throw Error(module);
 const f=path.join(out,module+'.lean');
 fs.writeFileSync(f,contents);
}
function emitStars(w,r){
 reset();
 const sid='Star'+w+Number(r);
 const col=r?[2,3,5]:[1,3,4];
 const states=[];
 function walk(s,cs){
   const id='s'+count++;
   const d='p'+id,prefix='starStates '+w+' '+litList(cs)+' '+id;
   const ss='private def '+id+' : State := '+litState(s)+'\n';
   if(!cs.length){states.push(s);return [[""+litState(s)],''];}
   const c=cs[0],rem=cs.slice(1),g=adj(s),L=g.get(w)||[], ds=[];
   for(let a=0;a<=s.A;a++){
     const v=w^(1<<a);
     if(L.some(x=>x[0]===v||x[1]===c)||(g.get(v)||[]).some(x=>x[1]===c)||has6(g,w,v,c))continue;
     ds.push(a);
   }
   const sub=ds.map(a=>walk(add(s,w,a,c),rem));
   const flat=sub.flatMap(p=>p[0]);
   const kid=sub.map(p=>p[1]).filter(x=>x);
   funcs.push(ss+'private theorem '+d+' : '+prefix+' = '+litList(flat)+' := by\n'
         +'  rw [starStates]\n'
         +'  have opts : starOptions '+w+' '+c+' '+id+' = '+litList(ds)+' := by rfl\n'
         +'  simp only [opts,List.flatMap_cons,List.flatMap_nil'+(kid.length?','+kid.join(','):'')+'] <;> rfl\n');
   return [flat,d];
 }
 const [data,proof]=walk(st(w,r),col);
 funcs.push('def enumerated'+sid+' : List State := '+litList(data)+'\n'
      +'theorem actual'+sid+' : starStates '+w+' (starColors '+r+') (seven '+w+' '+r+
      ') = enumerated'+sid+' := '+proof+'\n');
 if(w===20){
   const rootIndex=funcs.length-2;
   let top=funcs[rootIndex];
   const captured=top.match(/flatMap_nil,((?:ps\d+,)*ps\d+)\]/);
   if(!captured)throw Error('Missing star children '+sid);
   const names=[]; let cursor=0;
   const siblings=captured[1].split(',');
   siblings.forEach((kid,k)=>{
     const last=funcs.findIndex((src,i)=>i>=cursor&&src.includes('private theorem '+kid+' :'));
     if(last<cursor||last>=rootIndex)throw Error('Bad star subsection '+kid);
     const symbol='star'+w+Number(r)+'Child'+k;
     const child=funcs.slice(cursor,last+1);
     child[child.length-1]=child[child.length-1].replace('private theorem '+kid+' :','theorem '+symbol+' :');
     const name='Cert'+sid+'Chunk'+k;
     const saved=funcs; funcs=child;
     put(name,moduleText(['CertStarBase']));
     funcs=saved;
     names.push(name);
     top=top.replace(new RegExp('\\b'+kid+'\\b','g'),symbol);
     cursor=last+1;
   });
   if(cursor!==rootIndex)throw Error('Unaccounted-for star branches '+sid);
   funcs=[top,funcs[rootIndex+1]];
   put('Cert'+sid,moduleText([...names,'CertStarBase']));
 }else{
   put('Cert'+sid,moduleText(['CertStarBase']));
 }
 return {sid,states,children:w===20?Array.from({length:5},(_,k)=>'Cert'+sid+'Chunk'+k):[]};
}
const known={};
function emitRoot(a){
 const {D,w,r,i,j,plan:pl}=a, id=''+w+Number(r)+i+j, prefix='Cert'+(D?'D':'C')+id;
 reset();
 if(!D){
   const n=root(st(w,r),w,r,i,pl), proof=emit(n);
   funcs.push('theorem c'+id+' : oppositePlan (seven '+w+' '+r+') (sevenRoute '+w+' '+r+') '+i+
       ' (cPlan '+w+' '+r+' '+i+' '+j+') = false := '+proof+'\n');
   put(prefix,moduleText(['CertSound','CertPlans']));
   return {D,w,r,i,j,module:prefix,count:n.count,chunks,nodes};
 }
 const sidkey=''+w+Number(r);
 const {sid,states}=known[sidkey]??(known[sidkey]=emitStars(w,r));
 reset();
 // Per-star chunks keep each parser input and kernel process bounded.
 const names=[];
 let block=0, total=0, sumC=0,sumN=0;
 for(let h=0;h<states.length;h++){
   const s=states[h],n=root(s,w,r,i,pl),proof=emit(n);
   total+=n.count;
   funcs.push('theorem ds'+id+'x'+h+' : oppositePlan '+litState(s)+' (sevenRoute '+w+' '+r+') '+i+
      ' (dPlan '+w+' '+r+' '+i+' '+j+') = false := '+proof+'\n');
   if(funcs.length>=150||h+1===states.length){
      const f=prefix+'Part'+(++block); names.push(f);
      put(f,moduleText(['CertSound','CertPlans']));
      sumC+=chunks;sumN+=nodes;reset();
   }
 }
 funcs.push('theorem d'+id+' : fillStar '+w+' (starColors '+r+') (seven '+w+' '+r+')\n'
       +'    (fun s => oppositePlan s (sevenRoute '+w+' '+r+') '+i+' (dPlan '+w+' '+r+' '+i+' '+j+')) = false := by\n'
       +'  rw [fillStar_eq_any, actual'+sid+']\n'
       +'  apply Bool.eq_false_iff.mpr\n'
       +'  intro h\n'
       +'  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h\n'
       +'  simp only [enumerated'+sid+', List.mem_cons,List.mem_nil_iff,or_false] at hs\n'
       +'  rcases hs with '+states.map(()=> 'rfl').join(' | ')+'\n'
       +states.map((_,h)=>'  · exact Bool.noConfusion (h.symm.trans ds'+id+'x'+h+')\n').join(''));
 put(prefix,moduleText(['Cert'+sid,...names]));
 return {D,w,r,i,j,module:prefix,parts:names,count:total,chunks:sumC,nodes:sumN};
}
function assemble(records){
 reset();
 funcs.push('theorem cExtreme_checked {w : Nat} {rev : Bool} {i j : Nat}\n'
     +'    (hw : w∈tailEnds) (_hi : i∈innerIndices rev)\n'
     +'    (he : (rev=false ∧ i=4 ∧ j=5) ∨ (rev=true ∧ i=2 ∧ j=0)) :\n'
     +'    oppositePlan (seven w rev) (sevenRoute w rev) i (cPlan w rev i j) = false := by\n'
     +'  simp only [tailEnds,List.mem_cons,List.not_mem_nil,or_false] at hw\n'
     +'  rcases hw with rfl | rfl | rfl | rfl <;> rcases he with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩\n'
     +[5,6,12,20].flatMap(w=>['  · exact c'+w+'045','  · exact c'+w+'120']).join('\n')+'\n');
 funcs.push('theorem dRoot_checked {w : Nat} {rev : Bool} {i j : Nat}\n'
     +'    (hw : w∈tailEnds) (hi : i∈innerIndices rev) (hj1 : 1≤j) (hj3 : j≤3) :\n'
     +'    fillStar w (starColors rev) (seven w rev)\n'
     +'      (fun s => oppositePlan s (sevenRoute w rev) i (dPlan w rev i j)) = false := by\n'
     +'  have hj : j=1 ∨ j=2 ∨ j=3 := by omega\n'
     +'  simp only [tailEnds,List.mem_cons,List.not_mem_nil,or_false] at hw\n'
     +'  rcases hw with rfl | rfl | rfl | rfl <;> cases rev <;>\n'
     +'    simp [innerIndices] at hi <;> rcases hi with rfl | rfl <;> rcases hj with rfl | rfl | rfl\n'
     +[5,6,12,20].flatMap(w=>[false,true].flatMap(r=>(r?[2,3]:[3,4]).flatMap(i=>[1,2,3].map(j=>
         '  · exact d'+w+Number(r)+i+j)))).join('\n')+'\n');
 put('CertFinite',moduleText(records.map(a=>a.module)));
}
const wanted=plansChecked.filter(p=>only?only===''+p.w+Number(p.r)+p.i+p.j:
                        smoke ? ((!p.D&&p.w===5&&!p.r)||(p.D&&p.w===5&&!p.r&&p.i===4&&p.j===1)) : true);
if(!wanted.length)throw Error('No matching roots');
const records=wanted.map(emitRoot);
if(!smoke&&!only)assemble(records);
const modules=['Cert','CertPlans','CertSound','CertStarBase',...Object.values(known).flatMap(x=>[...x.children,'Cert'+x.sid]),
               ...records.flatMap(r=>[...(r.parts||[]),r.module])];
if(!smoke&&!only)modules.push('CertFinite');
const result={roots:records.length,modules,records};
fs.writeFileSync(path.join(__dirname, smoke||only?'cert-smoke-plan.json':'cert-build-plan.json'), JSON.stringify(result,null,2)+'\n');
console.log(JSON.stringify({modules:modules.length,roots:records.length,totalEntries:records.reduce((a,r)=>a+r.count,0)}));