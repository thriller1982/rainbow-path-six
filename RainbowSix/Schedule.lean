import RainbowSix.Routing

namespace RainbowSix
namespace Graph

variable {V : Type} (G : Graph V)

def arcsFrom (sources : List V) : List (V × V) :=
  sources.flatMap fun x => (G.neighbors x).map fun y => (x,y)

theorem mem_arcsFrom {sources : List V} {x y : V} :
    (x,y) ∈ G.arcsFrom sources ↔ x ∈ sources ∧ G.adj x y = true := by
  constructor
  · intro hm
    obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp hm
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp hmem
    cases eq
    exact ⟨ha,G.mem_neighbors.mp hb⟩
  · rintro ⟨hx,hy⟩
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,G.mem_neighbors.mpr hy,rfl⟩⟩

theorem arcsFrom_nodup {xs : List V} (hx : xs.Nodup) : (G.arcsFrom xs).Nodup := by
  change (G.arcsFrom xs).Pairwise (· ≠ ·)
  rw [arcsFrom, List.pairwise_flatMap]
  constructor
  · intro x _
    exact List.pairwise_map.mpr ((G.nodup_neighbors x).imp (fun ne eq => ne (congrArg Prod.snd eq)))
  · apply hx.imp
    intro x y ne a ha b hb eq
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hb
    exact ne (congrArg Prod.fst eq)

theorem arcsFrom_length (xs : List V) :
    (G.arcsFrom xs).length = (xs.map G.deg).sum := by
  induction xs with
  | nil => simp [arcsFrom]
  | cons x xs ih =>
    simp only [arcsFrom, List.flatMap_cons, List.length_append, List.length_map,
      List.map_cons, List.sum_cons]
    rw [← ih]
    rfl

/-- Each undirected edge is oriented from the false side to the true side. -/
def forwardArcs (side : V → Bool) : List (V × V) :=
  G.arcsFrom (G.vertices.filter (fun x => !(side x)))

def backwardArcs (side : V → Bool) : List (V × V) :=
  G.arcsFrom (G.vertices.filter side)

theorem mem_forwardArcs {side : V → Bool} {x y : V} :
    (x,y) ∈ G.forwardArcs side ↔ side x = false ∧ G.adj x y = true := by
  rw [forwardArcs,G.mem_arcsFrom,List.mem_filter]
  constructor
  · rintro ⟨⟨_,hs⟩,he⟩
    exact ⟨by simpa using hs,he⟩
  · rintro ⟨hs,he⟩
    exact ⟨⟨(G.ends he).1,by simp [hs]⟩,he⟩

theorem mem_backwardArcs {side : V → Bool} {x y : V} :
    (x,y) ∈ G.backwardArcs side ↔ side x = true ∧ G.adj x y = true := by
  rw [backwardArcs,G.mem_arcsFrom,List.mem_filter]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨(G.ends h.2).1,h.1⟩,h.2⟩⟩

private theorem forwardArcs_nodup (side : V → Bool) : (G.forwardArcs side).Nodup :=
  G.arcsFrom_nodup (G.nodup_vertices.filter _)

private theorem backwardArcs_nodup (side : V → Bool) : (G.backwardArcs side).Nodup :=
  G.arcsFrom_nodup (G.nodup_vertices.filter _)

private theorem partition_arcs (side : V → Bool) (xs : List V) :
    (G.arcsFrom (xs.filter (fun x => !(side x)))).length +
      (G.arcsFrom (xs.filter side)).length = (G.arcsFrom xs).length := by
  induction xs with
  | nil => simp [arcsFrom]
  | cons a xs ih =>
    cases h : side a <;> simp [arcsFrom, h] at * <;> omega

theorem twice_forward_eq_degreeSum [DecidableEq V] (side : V → Bool) (hb : G.Bipartite side) :
    2 * (G.forwardArcs side).length = G.degreeSum := by
  have hp : ((G.forwardArcs side).map Prod.swap).Perm (G.backwardArcs side) := by
    apply counting_perm_from_nodup
    · exact List.pairwise_map.mpr ((G.forwardArcs_nodup side).imp
        (fun ne eq => ne (by simpa using congrArg Prod.swap eq)))
    · exact G.backwardArcs_nodup side
    · intro p
      obtain ⟨x,y⟩ := p
      constructor
      · intro hm
        obtain ⟨⟨a,b⟩, ha, eq⟩ := List.mem_map.mp hm
        cases eq
        obtain ⟨hs,he⟩ := G.mem_forwardArcs.mp ha
        have hne := hb he
        have hs' : side b = true := by cases h : side b <;> simp_all
        exact G.mem_backwardArcs.mpr ⟨hs',G.flip he⟩
      · intro hm
        obtain ⟨hs,he⟩ := G.mem_backwardArcs.mp hm
        have hne := hb he
        have hs' : side y = false := by cases h : side y <;> simp_all
        exact List.mem_map.mpr ⟨(y,x),G.mem_forwardArcs.mpr ⟨hs',G.flip he⟩,rfl⟩
  have hlen := hp.length_eq
  rw [List.length_map] at hlen
  have hpart := G.partition_arcs side G.vertices
  rw [G.arcsFrom_length G.vertices] at hpart
  change (G.forwardArcs side).length + (G.backwardArcs side).length = G.degreeSum at hpart
  omega

/-- Sort only by color; edges of the same color will be disjoint for a proper coloring. -/
def schedule (side : V → Bool) : List (Swap V) :=
  ((G.forwardArcs side).map fun (x,y) => (⟨x,y,G.color x y⟩ : Swap V)).mergeSort
    (fun e f => decide (e.color ≤ f.color))

theorem mem_schedule {side : V → Bool} {e : Swap V} :
    e ∈ G.schedule side ↔ side e.left = false ∧ e.Valid G := by
  obtain ⟨x,y,c⟩ := e
  rw [schedule,List.mem_mergeSort]
  constructor
  · intro hm
    obtain ⟨⟨a,b⟩, hp, eq⟩ := List.mem_map.mp hm
    cases eq
    obtain ⟨hs,he⟩ := G.mem_forwardArcs.mp hp
    exact ⟨hs,he,rfl⟩
  · rintro ⟨hs,he,eq⟩
    exact List.mem_map.mpr ⟨(x,y),G.mem_forwardArcs.mpr ⟨hs,he⟩,by simp [eq]⟩

theorem schedule_valid (side : V → Bool) {e : Swap V} (hm : e ∈ G.schedule side) :
    e.Valid G := (G.mem_schedule.mp hm).2

theorem schedule_length (side : V → Bool) : (G.schedule side).length = (G.forwardArcs side).length := by
  simp [schedule]

theorem twice_schedule_eq_degreeSum [DecidableEq V] (side : V → Bool)
    (hb : G.Bipartite side) : 2 * (G.schedule side).length = G.degreeSum := by
  rw [G.schedule_length,G.twice_forward_eq_degreeSum side hb]

private theorem schedule_nodup (side : V → Bool) : (G.schedule side).Nodup := by
  unfold schedule
  apply (List.mergeSort_perm _ _).nodup_iff.mpr
  apply List.pairwise_map.mpr
  apply (G.forwardArcs_nodup side).imp
  rintro ⟨a,b⟩ ⟨c,d⟩ ne eq
  cases eq
  exact ne rfl

private theorem eq_of_ends {e f : Swap V} (l : e.left = f.left)
    (r : e.right = f.right) (c : e.color = f.color) : e = f := by
  cases e
  cases f
  simp_all

theorem schedule_pairwise (side : V → Bool) (hb : G.Bipartite side) (hp : G.Proper) :
    (G.schedule side).Pairwise Swap.Before := by
  have ho : (G.schedule side).Pairwise (fun e f => decide (e.color ≤ f.color) = true) := by
    unfold schedule
    apply List.sorted_mergeSort (le := fun (e f : Swap V) => decide (e.color ≤ f.color))
    · intro a b c
      simp only [decide_eq_true_eq]
      omega
    · intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact Nat.le_total _ _
  apply (ho.and (G.schedule_nodup side)).imp_of_mem
  intro e f hem hfm prop
  obtain ⟨ord,ne⟩ := prop
  obtain ⟨es,he,ec⟩ := G.mem_schedule.mp hem
  obtain ⟨fs,hf,fc⟩ := G.mem_schedule.mp hfm
  refine ⟨of_decide_eq_true ord, fun cc => ?_,⟩
  have er : side e.right = true := by
    have := hb he
    cases h : side e.right <;> simp_all
  have fr : side f.right = true := by
    have := hb hf
    cases h : side f.right <;> simp_all
  refine ⟨?_,?_,?_,?_⟩
  · intro eq
    have hadj : G.adj e.left f.right = true := by simpa only [eq] using hf
    have hcol : G.color e.left e.right = G.color e.left f.right := by rw [ec,eq,fc,cc]
    exact ne (eq_of_ends eq (hp he hadj hcol) cc)
  · intro eq
    simp [eq,fr] at es
  · intro eq
    simp [eq,fs] at er
  · intro eq
    have hadj : G.adj e.right f.left = true := by simpa only [eq] using G.flip hf
    have hcol : G.color e.right e.left = G.color e.right f.left := by
      rw [G.color_symm e.right e.left,ec,eq,G.color_symm f.right f.left,fc,cc]
    exact ne (eq_of_ends (hp (G.flip he) hadj hcol) eq cc)

end Graph

namespace Swap

/-- A threshold splits a valid color order into a consecutive prefix and tail. -/
theorem partition_sorted {V : Type} {S : List (Swap V)} (hs : S.Pairwise Before) (k : Nat) :
    S = S.filter (fun e => decide (e.color < k)) ++
      S.filter (fun e => decide (k ≤ e.color)) := by
  induction S with
  | nil => rfl
  | cons e S ih =>
    have h := List.pairwise_cons.mp hs
    by_cases hk : e.color < k
    · have hnot : ¬ k ≤ e.color := by omega
      simpa [List.filter_cons, hk, hnot] using congrArg (List.cons e) (ih h.2)
    · have hge : k ≤ e.color := by omega
      have all_ge (f : Swap V) (hf : f ∈ S) : k ≤ f.color := Nat.le_trans hge (h.1 f hf).1
      have lo : S.filter (fun f => decide (f.color < k)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro f hf he
        have hf' := of_decide_eq_true he
        have hg := all_ge f hf
        omega
      have hi : S.filter (fun f => decide (k ≤ f.color)) = S := by
        apply List.filter_eq_self.mpr
        intro f hf
        exact decide_eq_true (all_ge f hf)
      simp [hk,hge,lo,hi]

end Swap

end RainbowSix
