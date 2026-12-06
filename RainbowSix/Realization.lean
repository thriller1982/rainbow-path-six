import RainbowSix.CertPath
import RainbowSix.Normalize
import RainbowSix.Cert

namespace RainbowSix
namespace Cert

open Check

structure Realization {n : Nat} (G : Graph (Vertex n)) (root : Vertex n)
    (s : State) (axes : List (Fin n)) (colors : Nat → Nat) : Prop where
  axesLength : axes.length = s.axes
  axesNodup : axes.Nodup
  colorInj : ∀ {i j}, i < s.colors → j < s.colors → colors i = colors j → i=j
  edgeBounds : ∀ e ∈ s.edges, e.u < 2 ^ s.axes ∧ e.v < 2 ^ s.axes ∧ e.c < s.colors
  edgeReal : ∀ e ∈ s.edges, RealEdge G (decode root axes) colors e

theorem edgeColor_some {g : Edges} {u v c : Nat} (h : edgeColor g u v = some c) :
    (v,c) ∈ incident g u := by
  obtain ⟨⟨p,q⟩,hp,he⟩ := List.exists_of_findSome?_eq_some h
  by_cases e : p = v
  · subst p
    have rq : q = c := by simpa using he
    simpa [rq] using hp
  · simp [e] at he

theorem edgeColor_none {g : Edges} {u v : Nat} (h : edgeColor g u v = none) :
    ∀ c, (v,c) ∉ incident g u := by
  intro c hc
  have he := (List.findSome?_eq_none_iff.mp h) _ hc
  simp at he

theorem fresh_real {n : Nat} {G : Graph (Vertex n)} {root : Vertex n}
    {s : State} {axes : List (Fin n)} {colors : Nat → Nat}
    (R : Realization G root s axes colors) (hp : G.Proper)
    {u v c : Nat} (ub : u < 2 ^ s.axes) (vb : v < 2 ^ s.axes)
    (adj : RealEdge G (decode root axes) colors ⟨u,v,c⟩)
    (abs : edgeColor s.edges u v = none) :
    fresh s.edges u v c = true := by
  simp only [fresh,Bool.and_eq_true,Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · intro hany
    obtain ⟨⟨z,k⟩,hm,he⟩ := List.any_eq_true.mp hany
    simp only [Bool.or_eq_true,beq_iff_eq] at he
    rcases he with rfl | rfl
    · exact edgeColor_none abs _ hm
    · have h := incident_real G _ _ R.edgeReal hm
      have bb := incident_bounds R.edgeBounds hm
      have eq := hp h.1 adj.1 (h.2.trans adj.2.symm)
      have eq' := decode_injective_below root R.axesNodup (R.axesLength ▸ bb.2.1)
        (R.axesLength ▸ vb) eq
      change z = v at eq'
      subst z
      exact edgeColor_none abs _ hm
  · intro hany
    obtain ⟨⟨z,k⟩,hm,he⟩ := List.any_eq_true.mp hany
    simp only [beq_iff_eq] at he
    subst k
    have h := incident_real G _ _ R.edgeReal hm
    have bb := incident_bounds R.edgeBounds hm
    have eq := hp h.1 (G.flip adj.1)
      (h.2.trans ((G.color_symm _ _).trans adj.2).symm)
    have eq' := decode_injective_below root R.axesNodup (R.axesLength ▸ bb.2.1)
      (R.axesLength ▸ ub) eq
    change z = u at eq'
    subst z
    have hm' : (u,c) ∈ incident s.edges v := hm
    obtain ⟨f,hf,he⟩ := List.mem_filterMap.mp hm'
    apply edgeColor_none abs c
    apply List.mem_filterMap.mpr
    refine ⟨f,hf,?_⟩
    have ne : u ≠ v := fun eq => G.ne_of_adj adj.1 (congrArg (decode root axes) eq)
    unfold Edge.from at he ⊢
    split at he
    · rename_i h
      simp only [beq_iff_eq, Option.some.injEq, Prod.mk.injEq] at h he
      obtain ⟨hfv,hfc⟩ := he
      simp [← h, hfv, hfc, ne]
    · rename_i hn
      split at he
      · rename_i heq
        simp only [beq_iff_eq, Option.some.injEq, Prod.mk.injEq] at heq he
        obtain ⟨hfu,hfc⟩ := he
        simp [← hfu,hfc,heq]
      · contradiction

theorem real_feasible {n : Nat} {G : Graph (Vertex n)} {root : Vertex n} {s : State}
    {axes : List (Fin n)} {colors : Nat → Nat}
    (R : Realization G root s axes colors) (noSix : ¬ G.HasSix)
    {u v c : Nat} (ub : u < 2 ^ s.axes) (vb : v < 2 ^ s.axes) (cb : c < s.colors)
    (adj : RealEdge G (decode root axes) colors ⟨u,v,c⟩) :
    through s.edges ⟨u,v,c⟩ = false := by
  cases h : through s.edges ⟨u,v,c⟩
  · rfl
  · exact False.elim (noSix (through_sound G _ _ _ _ _ _ R.edgeReal R.edgeBounds
      (fun hi hj e => decode_injective_below root R.axesNodup (R.axesLength ▸ hi)
        (R.axesLength ▸ hj) e) R.colorInj adj ⟨ub,vb,cb⟩ h))

/-- Extend an axis enumeration by at most one label and preserve all old masks. -/
theorem extend_axis {n : Nat} (root : Vertex n) (axes : List (Fin n)) (nd : axes.Nodup)
    {u : Nat} (hu : u < 2 ^ axes.length) {v : Vertex n}
    (adj : CubeAdjacent (decode root axes u) v) :
    ∃ (d : Nat) (as' : List (Fin n)), d ≤ axes.length ∧
      as'.length = max axes.length (d+1) ∧ as'.Nodup ∧
      (∀ j < 2 ^ axes.length, decode root as' j = decode root axes j) ∧
      vertexOnAxis u d < 2 ^ as'.length ∧ decode root as' (vertexOnAxis u d) = v := by
  obtain ⟨a,ha⟩ := flip_of_cubeAdjacent adj
  by_cases mem : a ∈ axes
  · have lt := (axisIndex_lt_iff axes a).mpr mem
    refine ⟨axisIndex axes a,axes, by omega, (Nat.max_eq_left (by omega)).symm,
      nd, fun _ _ => rfl, onAxis_lt_pow hu lt, ?_⟩
    rw [vertexOnAxis, decode_on_axis root nd u lt,getElem_axisIndex lt,ha]
  · have na : (axes ++ [a]).Nodup := axes_append_nodup nd mem
    have hlt : axes.length < (axes ++ [a]).length := by simp
    have hup : u < 2 ^ (axes ++ [a]).length :=
      Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by simp))
    refine ⟨axes.length,axes ++ [a],Nat.le_refl _,by simp,na,
      fun _ hh => decode_append_axis root axes a hh,onAxis_lt_pow hup hlt,?_⟩
    rw [vertexOnAxis, decode_on_axis root na u hlt,decode_append_axis root axes a hu,ha]
    simp

theorem extend_color (f : Nat → Nat) (k actual : Nat)
    (inj : ∀ {i j}, i < k → j < k → f i = f j → i=j) :
    ∃ (c : Nat) (f' : Nat → Nat), c ≤ k ∧ f' c = actual ∧
      (∀ i < k, f' i = f i) ∧
      (∀ {i j}, i < max k (c+1) → j < max k (c+1) → f' i = f' j → i=j) := by
  classical
  by_cases h : ∃ c < k, f c = actual
  · obtain ⟨c,hc,he⟩ := h
    refine ⟨c,f,by omega,he,fun _ _ => rfl,?_⟩
    simpa [Nat.max_eq_left (show c+1 ≤ k by omega)] using @inj
  · let f' (j : Nat) := if j = k then actual else f j
    refine ⟨k,f',Nat.le_refl _,by simp [f'],fun i hi => by simp [f',Nat.ne_of_lt hi],?_⟩
    intro i j hi hj he
    have hi' : i ≤ k := by omega
    have hj' : j ≤ k := by omega
    by_cases ei : i = k <;> by_cases ej : j = k
    · omega
    · exact False.elim (h ⟨j,by omega,by simpa [f',ei,ej] using he.symm⟩)
    · exact False.elim (h ⟨i,by omega,by simpa [f',ei,ej] using he⟩)
    · exact inj (by omega) (by omega) (by simpa [f',ei,ej] using he)

structure Extension {n : Nat} {G : Graph (Vertex n)} {root : Vertex n}
    {s : State} {axes : List (Fin n)} {f : Nat → Nat}
    (R : Realization G root s axes f) (u : Nat) (v : Vertex n) (actual : Nat)
    (m : Move) (ys : List (Fin n)) (f' : Nat → Nat) : Prop where
  real : Realization G root (moveState s u m) ys f'
  axesLe : s.axes ≤ (moveState s u m).axes
  colorsLe : s.colors ≤ (moveState s u m).colors
  keepsV : ∀ i < 2 ^ s.axes, decode root ys i = decode root axes i
  keepsC : ∀ i < s.colors, f' i = f i
  axisBound : vertexOnAxis u m.axis < 2 ^ (moveState s u m).axes
  colorBound : m.color < (moveState s u m).colors
  endpoint : decode root ys (vertexOnAxis u m.axis) = v
  color : f' m.color = actual
  feasible : Cert.feasible s u m = true
  move_mem : ∀ b bound used, eligible b bound used m.color = true →
    m ∈ moves b s u bound used
  new_if_unknown : ∀ c < s.colors, f c ≠ actual → (m.color ≠ c)

theorem normalized_step {n : Nat} {G : Graph (Vertex n)} {root : Vertex n}
    {s : State} {axes : List (Fin n)} {f : Nat → Nat}
    (R : Realization G root s axes f) (hp : G.Proper) (H : ¬ G.HasSix)
    (cube : ∀ {x y}, G.adj x y = true → CubeAdjacent x y)
    {u : Nat} (ub : u < 2 ^ s.axes) {v : Vertex n} (e : G.adj (decode root axes u) v = true) :
    ∃ m ys f', Extension R u v (G.color (decode root axes u) v) m ys f' := by
  obtain ⟨d,ys,dle,yl,yn,ykeep,yb,yv⟩ :=
    extend_axis root axes R.axesNodup (R.axesLength ▸ ub) (cube e)
  rw [R.axesLength] at dle yl ykeep
  obtain ⟨c,f',cle,fc,ckeep,fi⟩ := extend_color f s.colors _ R.colorInj
  let z := vertexOnAxis u d
  let t : State := ⟨s.edges, max s.axes (d+1), max s.colors (c+1)⟩
  have al : s.axes ≤ t.axes := Nat.le_max_left ..
  have cl : s.colors ≤ t.colors := Nat.le_max_left ..
  have bMon : 2 ^ s.axes ≤ 2 ^ t.axes := Nat.pow_le_pow_right (by decide) al
  have tR : Realization G root t ys f' := by
    refine ⟨yl,yn,fi,?_,?_⟩
    · intro g hg
      obtain ⟨p,q,r⟩ := R.edgeBounds g hg
      exact ⟨Nat.lt_of_lt_of_le p bMon,Nat.lt_of_lt_of_le q bMon,Nat.lt_of_lt_of_le r cl⟩
    · intro g hg
      have ⟨u0,v0,c0⟩ := R.edgeBounds g hg
      unfold RealEdge
      rw [ykeep _ u0,ykeep _ v0,ckeep _ c0]
      exact R.edgeReal g hg
  have zbt : z < 2 ^ t.axes := by
    change vertexOnAxis u d < 2 ^ max s.axes (d+1)
    simpa only [yl] using yb
  have cbt : c < t.colors := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right ..)
  have adj : RealEdge G (decode root ys) f' ⟨u,z,c⟩ := by
    unfold RealEdge
    simp only
    rw [ykeep _ ub,yv,fc]
    exact ⟨e,rfl⟩
  have unk (i : Nat) (hi : i < s.colors) (hne : f i ≠ G.color (decode root axes u) v) : c ≠ i := by
    intro eq
    exact hne ((ckeep i hi).symm.trans (eq ▸ fc))
  have dm : d ∈ List.range (s.axes+1) := List.mem_range.mpr (by omega)
  cases old : edgeColor s.edges u z with
  | none =>
    have fresh' : fresh s.edges u z c = true :=
      fresh_real tR hp (Nat.lt_of_lt_of_le ub bMon) zbt adj old
    have feas : through s.edges ⟨u,z,c⟩ = false :=
      real_feasible tR H (Nat.lt_of_lt_of_le ub bMon) zbt cbt adj
    let m : Move := ⟨d,c,true⟩
    refine ⟨m,ys,f',⟨?_,al,cl,ykeep,ckeep,zbt,cbt,yv,fc,by simp [feasible,m,z,feas],?_,unk⟩⟩
    · refine ⟨tR.axesLength,yn,fi,?_,?_⟩
      · intro g hg
        change g ∈ ⟨u,z,c⟩ :: s.edges at hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨Nat.lt_of_lt_of_le ub bMon,zbt,cbt⟩
        · exact tR.edgeBounds g hg
      · intro g hg
        change g ∈ ⟨u,z,c⟩ :: s.edges at hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact adj
        · exact tR.edgeReal g hg
    · intro b bound used he
      apply List.mem_flatMap.mpr
      refine ⟨d,dm,?_⟩
      change m ∈ (match edgeColor s.edges u z with
        | some k => if eligible b bound used k then [Move.mk d k false] else []
        | none => ((List.range (s.colors+1)).filter fun k =>
            eligible b bound used k && fresh s.edges u z k).map fun k => Move.mk d k true)
      rw [old]
      exact List.mem_map.mpr ⟨c,List.mem_filter.mpr
        ⟨List.mem_range.mpr (by omega),by simp [he,fresh']⟩,rfl⟩
  | some k =>
    have mer := edgeColor_some old
    have ⟨_,zb,kb⟩ := incident_bounds R.edgeBounds mer
    have oldAdj := incident_real G _ _ tR.edgeReal mer
    have ck := fi cbt (Nat.lt_of_lt_of_le kb cl) (adj.2.symm.trans oldAdj.2)
    subst k
    have dlt : d < s.axes := by
      by_cases hh : d = s.axes
      · have hb := Nat.testBit_lt_two_pow zb
        have hu := Nat.testBit_lt_two_pow ub
        simp [z,vertexOnAxis,Nat.testBit_xor,Nat.shiftLeft_eq,Nat.testBit_two_pow,hh,hu] at hb
      · omega
    let m : Move := ⟨d,c,false⟩
    have vv : decode root axes z = v := (ykeep _ zb).symm.trans yv
    have ff : f c = G.color (decode root axes u) v := (ckeep c kb).symm.trans fc
    refine ⟨m,axes,f,⟨R,Nat.le_refl _,Nat.le_refl _,fun _ _ => rfl,fun _ _ => rfl,
      zb,kb,vv,ff,rfl,?_,unk⟩⟩
    intro b bound used he
    apply List.mem_flatMap.mpr
    refine ⟨d,dm,?_⟩
    change m ∈ (match edgeColor s.edges u z with
      | some k => if eligible b bound used k then [Move.mk d k false] else []
      | none => ((List.range (s.colors+1)).filter fun k =>
            eligible b bound used k && fresh s.edges u z k).map fun k => Move.mk d k true)
    simp [old,he,m]

end Cert
end RainbowSix
