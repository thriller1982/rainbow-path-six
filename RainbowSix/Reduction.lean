import RainbowSix.Bridge
import RainbowSix.Schedule
import RainbowSix.Relabel
import RainbowSix.Prefixes

namespace RainbowSix
namespace Swap

variable {V : Type}

theorem split_by_color (S : List (Swap V)) (threshold : Nat)
    (hs : S.Pairwise Before) :
    ∃ P T, S = P ++ T ∧ (∀ e ∈ P, e.color < threshold) ∧ (∀ e ∈ T, threshold ≤ e.color) := by
  induction S with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons e S ih =>
    obtain ⟨hbelow,hrest⟩ := List.pairwise_cons.mp hs
    by_cases h : e.color < threshold
    · obtain ⟨P,T,he,hP,hT⟩ := ih hrest
      refine ⟨e::P,T,by simp only [List.cons_append,he],?_,hT⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact h
      · exact hP f hf
    · refine ⟨[],e::S,rfl,by simp,?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · omega
      · have d := (hbelow f hf).1
        omega

end Swap
namespace Graph

variable {V : Type}

/-- The degree bound branch in which no rainbow walk has seven or more moves.
The stated walk bound is an independent structural obligation. -/
theorem degreeSum_lt_six_of_walk_cap [DecidableEq V] (G : Graph V)
    (side : V → Bool) (hb : G.Bipartite side) (hp : G.Proper)
    (cap : ∀ p : List V, G.walk p → (G.pathColors p).Nodup → p.length ≤ 7)
    {v : V} (hv : v ∈ G.vertices) (low : G.deg v ≤ 5) :
    G.degreeSum < 6 * G.vertices.length := by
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
  have all_short : ∀ k ∈ lengths, k ≤ 6 := by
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
  have hh := no_seven_deficit lengths all_short
    ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,short⟩
  have swapends (e : Swap V) (he₁ : e ∈ S) :
      e.left ∈ G.vertices ∧ e.right ∈ G.vertices ∧ e.left ≠ e.right := by
    have ee := (he e he₁).1
    exact ⟨(G.ends ee).1,(G.ends ee).2,G.ne_of_adj ee⟩
  have count : lengths.sum = G.degreeSum := by
    change (G.vertices.map (fun x => (Swap.itinerary S x).length)).sum = _
    rw [Swap.sum_itineraries _ G.nodup_vertices _ swapends]
    exact H.twice_schedule_eq_degreeSum side hb
  rw [count] at hh
  simpa [lengths] using hh

theorem cube_degree_bound_of_walk_cap {n : Nat} [DecidableEq (Vertex n)] (G : Graph (Vertex n))
    (cube : ∀ {u v}, G.adj u v = true → CubeAdjacent u v) (hp : G.Proper)
    (nonempty : G.vertices ≠ []) (noSix : ¬ G.HasSix)
    (cap : ∀ p : List (Vertex n), G.walk p → (G.pathColors p).Nodup → p.length ≤ 7) :
    G.degreeSum < 6 * G.vertices.length := by
  obtain ⟨v,hv,low⟩ : ∃ v, v ∈ G.vertices ∧ G.deg v ≤ 5 := by
    apply Classical.byContradiction
    intro hn
    apply noSix (G.hasSix_of_cube_minDegree cube hp nonempty ?_)
    intro x hx
    by_cases h : G.deg x ≤ 5
    · exact False.elim (hn ⟨x,hx,h⟩)
    · omega
  exact G.degreeSum_lt_six_of_walk_cap cubeParity (G.cube_bipartite cube) hp cap hv low


/-- The branch with no seven-step rainbow trace. Prefixes reduce all longer
traces to the same fixed-size obstruction. -/
theorem cube_degree_bound_without_seven_trace {n : Nat} [DecidableEq (Vertex n)]
    (G : Graph (Vertex n)) (cube : ∀ {u v}, G.adj u v = true → CubeAdjacent u v)
    (hp : G.Proper) (nonempty : G.vertices ≠ []) (noSix : ¬ G.HasSix)
    (noSeven : ∀ p : List (Vertex n), p.length = 8 → G.walk p → (G.pathColors p).Nodup → False) :
    G.degreeSum < 6 * G.vertices.length := by
  apply G.cube_degree_bound_of_walk_cap cube hp nonempty noSix
  intro p hw hc
  have hh := G.rainbow_walk_bound 8 noSeven p hw hc
  omega

/-- The exact remaining four-core obligation suffices for the unrestricted
edge bound. This reduction does not assert that the obligation has been met. -/
theorem cube_global_reduction {n : Nat} [DecidableEq (Vertex n)]
    (core : ∀ J : Graph (Vertex n),
      (∀ {u v}, J.adj u v = true → CubeAdjacent u v) → J.Proper →
      ¬ J.HasSix → J.vertices ≠ [] → (∀ v ∈ J.vertices, 4 ≤ J.deg v) →
      J.degreeSum < 6 * J.vertices.length)
    (G : Graph (Vertex n)) (cube : ∀ {u v}, G.adj u v = true → CubeAdjacent u v)
    (hp : G.Proper) (noSix : ¬ G.HasSix) (nonempty : G.vertices ≠ []) :
    (G.schedule cubeParity).length ≤ 3 * G.vertices.length - 1 := by
  let P (J : Graph (Vertex n)) : Prop :=
    (∀ {u v}, J.adj u v = true → CubeAdjacent u v) ∧ J.Proper ∧ ¬ J.HasSix
  have closed (J : Graph (Vertex n)) (v : Vertex n) (h : P J) : P (J.erase v) :=
    ⟨fun h' => h.1 (J.erase_adj.mp h').1, J.proper_erase h.2.1 v, J.noSix_erase h.2.2 v⟩
  have four (J : Graph (Vertex n)) (h : P J) (hne : J.vertices ≠ [])
      (hd : ∀ v ∈ J.vertices, 4 ≤ J.deg v) : J.degreeSum < 6 * J.vertices.length :=
    core J h.1 h.2.1 h.2.2 hne hd
  have h := Graph.peel_four_core P closed four G ⟨cube,hp,noSix⟩ nonempty
  have count := G.twice_schedule_eq_degreeSum cubeParity (G.cube_bipartite cube)
  exact G.edge_bound_from_degree_sum _ count.symm h

end Graph
end RainbowSix
