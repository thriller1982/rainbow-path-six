import RainbowSix.Reduction
import RainbowSix.TraceBound

namespace RainbowSix
namespace Graph

variable {V : Type}

theorem degreeSum_lt_of_walk_cap [DecidableEq V] (G : Graph V) (limit : Nat) (strict : 5 < limit)
    (side : V → Bool) (hb : G.Bipartite side) (hp : G.Proper)
    (cap : ∀ p : List V, G.walk p → (G.pathColors p).Nodup → p.length ≤ limit+1)
    {v : V} (hv : v ∈ G.vertices) (low : G.deg v ≤ 5) :
    G.degreeSum < limit * G.vertices.length := by
  let bound := G.colorBound
  let palette := (G.neighbors v).map (G.color v)
  let f := orderColor bound (bound+1) palette
  let H := G.recolor f
  let S := H.schedule side
  have inj : ∀ {i j : Nat}, f i = f j → i=j :=
    fun e => orderColor_injective bound (bound+1) palette e
  have hr : ∀ e ∈ S, Swap.Valid H e := fun _ h => (H.mem_schedule.mp h).2
  have hs : S.Pairwise Swap.Before := H.schedule_pairwise side hb (G.proper_recolor f inj hp)
  have he (e : Swap V) (h : e ∈ S) :
      G.adj e.left e.right = true ∧ f (G.color e.left e.right) = e.color :=
    hr e h
  have rank_small (e : Swap V) (h : e ∈ S) :
      e.color < bound+2 ↔ G.color e.left e.right ∉ palette := by
    obtain ⟨adjv,col⟩ := he e h
    have le : G.color e.left e.right ≤ bound := G.edge_color_le_bound adjv
    have ne : G.color e.left e.right ≠ bound+1 := by omega
    rw [← col]
    simp only [f,orderColor,if_neg ne,if_neg (Nat.not_lt.mpr le)]
    by_cases hm : G.color e.left e.right ∈ palette
    · simp [hm] <;> omega
    · simp [hm] <;> omega
  obtain ⟨P,T,split,Plo,Thi⟩ := Swap.split_by_color S (bound+2) hs
  have hP (e : Swap V) (hm : e ∈ P) : e ∈ S := by
    rw [split]; exact List.mem_append.mpr (Or.inl hm)
  have hT (e : Swap V) (hm : e ∈ T) : e ∈ S := by
    rw [split]; exact List.mem_append.mpr (Or.inr hm)
  have stationary : ∀ e ∈ P, e.next v = v := by
    intro e hm
    have ha := (he e (hP e hm)).1
    have away := (rank_small e (hP e hm)).mp (Plo e hm)
    have nl : v ≠ e.left := by
      intro q
      subst v
      exact away (List.mem_map.mpr ⟨e.right,G.mem_neighbors.mpr ha,rfl⟩)
    have nr : v ≠ e.right := by
      intro q
      subst v
      exact away (List.mem_map.mpr ⟨e.left,G.mem_neighbors.mpr (G.flip ha),G.color_symm _ _⟩)
    simp [Swap.next,nl,nr]
  have allows : ∀ e ∈ T, e.color ∈ palette.map f := by
    intro e hm
    have hne : ¬ e.color < bound+2 := Nat.not_lt.mpr (Thi e hm)
    have q : G.color e.left e.right ∈ palette := Classical.byContradiction fun k =>
      hne ((rank_small e (hT e hm)).mpr k)
    exact List.mem_map.mpr ⟨_,q,(he e (hT e hm)).2⟩
  have short : (Swap.itinerary S v).length ≤ 5 := by
    have hsT : T.Pairwise Swap.Before := by
      rw [split] at hs
      exact (List.pairwise_append.mp hs).2.1
    rw [split]
    have h := Swap.waits_then_short P T v stationary hsT (palette.map f) allows
    have hh : (palette.map f).length ≤ 5 := by simpa [palette,deg] using low
    exact Nat.le_trans h hh
  let lengths := G.vertices.map (fun x => (Swap.itinerary S x).length)
  have all_short : ∀ k ∈ lengths, k ≤ limit := by
    intro k hk
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hk
    obtain ⟨walk,colors⟩ := Swap.rainbow_walk_of_schedule H S x hr hs
    have work := (walk_recolor G f _).mp walk
    have nodup : (G.pathColors (Swap.verticesOf S x)).Nodup := by
      rw [show H = G.recolor f from rfl, pathColors_recolor] at colors
      exact (nodup_map_iff_of_inj f inj _).mp colors
    have h := cap _ work nodup
    rw [Swap.verticesOf_length] at h
    omega
  have hh := sum_bound_with_strict lengths id (fun _ => limit) all_short
    ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,by change (Swap.itinerary S v).length < limit; omega⟩
  have totalCap : (lengths.map (fun _ => limit)).sum = limit * lengths.length := by
    clear hh all_short
    induction lengths with
    | nil => simp
    | cons l r ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,ih]; omega
  have swapends (e : Swap V) (he₁ : e ∈ S) :
      e.left ∈ G.vertices ∧ e.right ∈ G.vertices ∧ e.left ≠ e.right := by
    have ee := (he e he₁).1
    exact ⟨(G.ends ee).1,(G.ends ee).2,G.ne_of_adj ee⟩
  have count : lengths.sum = G.degreeSum := by
    change (G.vertices.map (fun x => (Swap.itinerary S x).length)).sum = _
    rw [Swap.sum_itineraries _ G.nodup_vertices _ swapends]
    exact H.twice_schedule_eq_degreeSum side hb
  rw [List.map_id,totalCap,count] at hh
  simpa [lengths] using hh


/-- Unconditional upper bound on the number of edges of a nonempty
properly colored cube subgraph with no six-edge rainbow simple path.
This is the separate average-degree seven result, not the degree-six claim. -/
theorem cube_noSix_degreeSum_lt_seven {n : Nat} [DecidableEq (Vertex n)]
    (G : Graph (Vertex n)) (cube : ∀ {u v}, G.adj u v = true → CubeAdjacent u v)
    (proper : G.Proper) (noSix : ¬ G.HasSix) (nonempty : G.vertices ≠ []) :
    G.degreeSum < 7 * G.vertices.length := by
  let P (J : Graph (Vertex n)) : Prop :=
    (∀ {u v}, J.adj u v = true → CubeAdjacent u v) ∧ J.Proper ∧ ¬ J.HasSix
  have clo (J : Graph (Vertex n)) (v : Vertex n) (h : P J) : P (J.erase v) :=
    ⟨fun h' => h.1 (J.erase_adj.mp h').1,J.proper_erase h.2.1 v,J.noSix_erase h.2.2 v⟩
  have core (J : Graph (Vertex n)) (h : P J) (ne : J.vertices ≠ [])
      (hd : ∀ v ∈ J.vertices, 4 ≤ J.deg v) : J.degreeSum < 7 * J.vertices.length := by
    have bi : J.Bipartite cubeParity := J.cube_bipartite (fun h' => h.1 h')
    have k23 : J.K23Free := J.cube_k23Free (fun h' => h.1 h')
    obtain ⟨v,hv,low⟩ : ∃ v, v ∈ J.vertices ∧ J.deg v ≤ 5 := by
      apply Classical.byContradiction
      intro hn
      apply h.2.2 (J.hasSix_of_cube_minDegree h.1 h.2.1 ne ?_)
      intro x hx
      by_cases h5 : J.deg x ≤ 5
      · exact False.elim (hn ⟨x,hx,h5⟩)
      · omega
    exact J.degreeSum_lt_of_walk_cap 7 (by decide) cubeParity bi h.2.1
      (J.four_core_trail_le_seven bi k23 h.2.1 h.2.2 hd) hv low
  have aux : ∀ k (J : Graph (Vertex n)), J.vertices.length = k → P J → J.vertices ≠ [] →
      J.degreeSum < 7 * J.vertices.length := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro J eq h ne
      by_cases few : J.vertices.length = 1
      · rw [J.no_edges_with_one_vertex few,few]
        decide
      by_cases low : ∃ v ∈ J.vertices, J.deg v ≤ 3
      · obtain ⟨v,hv,low⟩ := low
        have size := erase_card_succ J hv
        have sum := degreeSum_erase_add J hv
        have hne : (J.erase v).vertices ≠ [] := by
          intro e
          rw [e] at size
          simp at size
          omega
        have smaller : (J.erase v).vertices.length < k := by omega
        have less := ih _ smaller (J.erase v) rfl (clo J v h) hne
        omega
      · exact core J h ne (fun v hv => by
          by_cases hdeg : J.deg v ≤ 3
          · exact False.elim (low ⟨v,hv,hdeg⟩)
          · omega)
  exact aux _ G rfl ⟨cube,proper,noSix⟩ nonempty

theorem cube_avg_seven_hasSix {n : Nat} [DecidableEq (Vertex n)]
    (G : Graph (Vertex n)) (cube : ∀ {u v}, G.adj u v = true → CubeAdjacent u v)
    (proper : G.Proper) (nonempty : G.vertices ≠ [])
    (average : 7 * G.vertices.length ≤ G.degreeSum) : G.HasSix := by
  apply Classical.byContradiction
  intro no
  have h := G.cube_noSix_degreeSum_lt_seven cube proper no nonempty
  omega

end Graph
end RainbowSix
