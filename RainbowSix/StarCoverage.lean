import RainbowSix.Realization

namespace RainbowSix
namespace Cert

open Check

private theorem move_is_insert {s : State} {w : Nat} {m : Move}
    (hm : m ∈ moves true s w (m.color+1) [])
    (abs : ∀ v, (v,m.color) ∉ incident s.edges w) :
    m.axis ≤ s.axes ∧ m.newEdge = true ∧
      fresh s.edges w (vertexOnAxis w m.axis) m.color = true := by
  obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp hm
  let v := vertexOnAxis w d
  change m ∈ (match edgeColor s.edges w v with
    | some k => if eligible true (m.color+1) [] k then [Move.mk d k false] else []
    | none => ((List.range (s.colors+1)).filter fun k =>
        eligible true (m.color+1) [] k && fresh s.edges w v k).map fun k => Move.mk d k true) at hm
  have db := List.mem_range.mp hd
  cases ec : edgeColor s.edges w v with
  | none =>
    rw [ec] at hm
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp hm
    subst m
    have fresh' := (List.mem_filter.mp hk).2
    simp only [Bool.and_eq_true] at fresh'
    exact ⟨Nat.le_of_lt_succ db,rfl,fresh'.2⟩
  | some k =>
    rw [ec] at hm
    by_cases ok : eligible true (m.color+1) [] k = true
    · simp only [if_pos ok, List.mem_singleton] at hm
      subst m
      exact False.elim (abs v (edgeColor_some ec))
    · simp [ok] at hm

/-- Add one prescribed old color at the star center. The meaning of all old
masks is retained, and the realization continues to use the original color map. -/
theorem insert_old_star_color {n : Nat} {G : Graph (Vertex n)} {root : Vertex n}
    {s : State} {axes : List (Fin n)} {f : Nat → Nat}
    (R : Realization G root s axes f) (hp : G.Proper) (H : ¬ G.HasSix)
    (cube : ∀ {x y}, G.adj x y = true → CubeAdjacent x y)
    {w c : Nat} (ub : w < 2 ^ s.axes) (cb : c < s.colors)
    (abs : ∀ v, (v,c) ∉ incident s.edges w)
    {v : Vertex n} (e : G.adj (decode root axes w) v = true)
    (actual : G.color (decode root axes w) v = f c) :
    ∃ (d : Nat) (ys : List (Fin n)), d ≤ s.axes ∧ s.addOK w d c = true ∧
      Realization G root (s.insert w d c) ys f ∧
      s.axes ≤ (s.insert w d c).axes ∧ (s.insert w d c).colors = s.colors ∧
      (∀ j < 2 ^ s.axes, decode root ys j = decode root axes j) := by
  obtain ⟨m,ys,f',ext⟩ := normalized_step R hp H cube ub e
  have eq : m.color = c := ext.real.colorInj ext.colorBound (Nat.lt_of_lt_of_le cb ext.colorsLe)
    (ext.color.trans (actual.trans (ext.keepsC c cb).symm))
  have elig : eligible true (m.color+1) [] m.color = true := by simp [eligible,timeOK]
  have mm := ext.move_mem true (m.color+1) [] elig
  obtain ⟨dl,ne,fr⟩ := move_is_insert mm (by simpa only [eq] using abs)
  have st : moveState s w m = s.insert w m.axis c := by simp [moveState,ne,eq]
  have cl : (s.insert w m.axis c).colors = s.colors := by
    simp [State.insert,Nat.max_eq_left (show c+1 ≤ s.colors by omega)]
  have feas : through s.edges ⟨w,vertexOnAxis w m.axis,c⟩ = false := by
    simpa [feasible,ne,eq] using ext.feasible
  have RR : Realization G root (s.insert w m.axis c) ys f' := st ▸ ext.real
  have fr' : fresh s.edges w (vertexOnAxis w m.axis) c = true := by simpa only [eq] using fr
  refine ⟨m.axis,ys,dl,by simp [State.addOK,feas,fr'],?_,st ▸ ext.axesLe,cl,ext.keepsV⟩
  refine ⟨RR.axesLength,RR.axesNodup,?_,RR.edgeBounds,?_⟩
  · intro j k hj hk he
    exact R.colorInj (cl ▸ hj) (cl ▸ hk) he
  · intro e he
    have hc := (RR.edgeBounds e he).2.2
    have hh := RR.edgeReal e he
    unfold RealEdge at hh ⊢
    rw [ext.keepsC e.c (cl ▸ hc)] at hh
    exact hh

private theorem incident_mono {s t : Edges} {u v c : Nat}
    (kept : ∀ e ∈ s, e ∈ t) (h : (v,c) ∈ incident s u) :
    (v,c) ∈ incident t u := by
  obtain ⟨e,he,hp⟩ := List.mem_filterMap.mp h
  exact List.mem_filterMap.mpr ⟨e,kept e he,hp⟩

private theorem insert_incident_old {s : State} {w d c v k : Nat}
    (h : (v,k) ∈ incident (s.insert w d c).edges w) :
    k = c ∨ (v,k) ∈ incident s.edges w := by
  obtain ⟨e,he,hr⟩ := List.mem_filterMap.mp h
  change e ∈ ⟨w,vertexOnAxis w d,c⟩ :: s.edges at he
  rcases List.mem_cons.mp he with he|he
  · subst e
    left
    simpa [Edge.from] using (congrArg (Option.map Prod.snd) hr).symm
  · exact Or.inr (List.mem_filterMap.mpr ⟨e,he,hr⟩)

private theorem insert_incident_new {s : State} {w d c : Nat} :
    (vertexOnAxis w d,c) ∈ incident (s.insert w d c).edges w :=
  List.mem_filterMap.mpr ⟨⟨w,vertexOnAxis w d,c⟩,List.mem_cons_self _ _,by simp [Edge.from]⟩

/-- The fixed-order star completion for D covers all specified actual edges.
Only axes may acquire a new label; all colors are already in the palette. -/
theorem fillStar_of_realization {n : Nat} {G : Graph (Vertex n)} {root : Vertex n}
    {f : Nat → Nat} (hp : G.Proper) (H : ¬ G.HasSix)
    (cube : ∀ {x y}, G.adj x y = true → CubeAdjacent x y)
    (w : Nat) (pending : List Nat) (done : State → Bool) :
    ∀ {s : State} {axes : List (Fin n)},
    Realization G root s axes f →
    w < 2 ^ s.axes →
    pending.Nodup →
    (∀ c ∈ pending, c < s.colors) →
    (∀ c ∈ pending, ∀ v, (v,c) ∉ incident s.edges w) →
    (∀ c ∈ pending, ∃ v, G.adj (decode root axes w) v = true ∧
      G.color (decode root axes w) v = f c) →
    (∀ (t : State) (ys : List (Fin n)), Realization G root t ys f →
      s.axes ≤ t.axes → t.colors = s.colors →
      (∀ j < 2 ^ s.axes, decode root ys j = decode root axes j) →
      (∀ e ∈ s.edges, e ∈ t.edges) →
      (∀ c ∈ pending, ∃ v, (v,c) ∈ incident t.edges w) →
      done t = true) →
    fillStar w pending s done = true := by
  induction pending with
  | nil =>
    intro s axes R ub nd labs abs actual finish
    exact finish s axes R (Nat.le_refl _) rfl (fun _ _ => rfl) (fun _ h => h)
      (fun c h => by simp at h)
  | cons c cs ih =>
    intro s axes R ub nd labs abs actual finish
    have hc : c ∈ c :: cs := List.mem_cons_self _ _
    have cn := List.nodup_cons.mp nd
    obtain ⟨v,e,actualC⟩ := actual c hc
    obtain ⟨d,ys,dle,add,RR,al,cl,keep⟩ :=
      insert_old_star_color R hp H cube ub (labs c hc) (abs c hc) e actualC
    let t := s.insert w d c
    have axisMon : 2 ^ s.axes ≤ 2 ^ t.axes := Nat.pow_le_pow_right (by decide) al
    have ub' := Nat.lt_of_lt_of_le ub axisMon
    have keepEdges (e : Edge) (he : e ∈ s.edges) : e ∈ t.edges := List.mem_cons_of_mem _ he
    have newAbs : ∀ k ∈ cs, ∀ z, (z,k) ∉ incident t.edges w := by
      intro k hk z hz
      rcases insert_incident_old hz with h|h
      · exact cn.1 (h ▸ hk)
      · exact abs k (List.mem_cons_of_mem _ hk) z h
    have newActual : ∀ k ∈ cs, ∃ z, G.adj (decode root ys w) z = true ∧
        G.color (decode root ys w) z = f k := by
      intro k hk
      rw [keep w ub]
      exact actual k (List.mem_cons_of_mem _ hk)
    have go : fillStar w cs t done = true := by
      apply ih RR ub' cn.2 (fun k hk => cl.symm ▸ labs k (List.mem_cons_of_mem _ hk)) newAbs newActual
      intro t' zs real tLe tCl kept retained now
      apply finish t' zs real (Nat.le_trans al tLe) (tCl.trans cl)
        (fun j hj => (kept j (Nat.lt_of_lt_of_le hj axisMon)).trans (keep j hj))
        (fun e he => retained e (keepEdges e he))
      intro k hk
      rcases List.mem_cons.mp hk with hk|hk
      · subst k
        exact ⟨vertexOnAxis w d,incident_mono retained insert_incident_new⟩
      · exact now k hk
    simp only [fillStar]
    apply List.any_eq_true.mpr
    refine ⟨d,List.mem_range.mpr (by omega),?_⟩
    simp [add,go,t]


/-- The seven-edge root has exactly one edge at the long-tail endpoint. -/
theorem seven_initial_incident (w : Nat) (rev : Bool) (hw : w ∈ tailEnds) :
    incident (seven w rev).edges w = [(4, if rev then 6 else 0)] := by
  simp only [tailEnds,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl <;> cases rev <;> decide

theorem seven_initial_star_nodup (rev : Bool) : (starColors rev).Nodup := by
  cases rev <;> decide

theorem seven_initial_star_bound (w : Nat) (rev : Bool) :
    ∀ c ∈ starColors rev, c < (seven w rev).colors := by
  change ∀ c ∈ starColors rev, c < 7
  cases rev <;> decide

theorem seven_initial_star_absent (w : Nat) (rev : Bool) (hw : w ∈ tailEnds) :
    ∀ c ∈ starColors rev, ∀ z, (z,c) ∉ incident (seven w rev).edges w := by
  rw [seven_initial_incident w rev hw]
  intro c hc z hz
  have eq := congrArg Prod.snd (List.mem_singleton.mp hz)
  simp only at eq
  subst c
  cases rev <;> simp [starColors] at hc

theorem seven_root_vertices_bounded (w : Nat) (rev : Bool) (hw : w ∈ tailEnds) :
    ∀ v ∈ sevenRoute w rev, v < 2 ^ (seven w rev).axes := by
  simp only [tailEnds,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl <;> cases rev <;> decide

theorem seven_root_center_bounded (w : Nat) (rev : Bool) (hw : w ∈ tailEnds) :
    w < 2 ^ (seven w rev).axes := by
  simp only [tailEnds,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl <;> cases rev <;> decide

end Cert
end RainbowSix


