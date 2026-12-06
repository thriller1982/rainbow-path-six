import RainbowSix.Reduction

namespace RainbowSix
namespace Graph

variable {V : Type} [DecidableEq V]

private theorem split_member {A : Type} {a : A} {l : List A} (h : a ∈ l) :
    ∃ P T, l = P ++ a :: T := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with e|e
    · subst b; exact ⟨[],l,rfl⟩
    · obtain ⟨P,T,hh⟩ := ih e
      exact ⟨b::P,T,by simp [hh]⟩

/-- At the chosen degree-four vertex an incident edge can be the first move of
both participating chips. The chip arriving at that vertex has ≤4 movements.
The opposite first movement is therefore not an interior transfer. -/
theorem order_for_short_arrival (G : Graph V) (side : V → Bool)
    (bi : G.Bipartite side) (proper : G.Proper)
    {v w : V} (edge : G.adj v w = true) (dw : G.deg w ≤ 4) :
    ∃ (f : Nat → Nat) (P T : List (Swap V)) (e : Swap V),
      (∀ {i j}, f i = f j → i=j) ∧
      (G.recolor f).schedule side = P ++ e :: T ∧
      Swap.itinerary P v = [] ∧ Swap.itinerary P w = [] ∧
      Swap.position P v = v ∧ Swap.position P w = w ∧
      e.next v = w ∧ e.next w = v ∧
      (Swap.itinerary ((G.recolor f).schedule side) v).length ≤ 4 := by
  let c := G.color v w
  let all := (G.neighbors w).map (G.color w)
  let last := all.erase c
  let bound := G.colorBound
  let f := orderColor bound c last
  let H := G.recolor f
  let S := H.schedule side
  have inj : ∀ {i j : Nat}, f i = f j → i=j :=
    fun h => orderColor_injective bound c last h
  have fp : f c = 0 := orderColor_first bound c last
  have ab : v ≠ w := G.ne_of_adj edge
  have hc : c ∈ all := List.mem_map.mpr ⟨v,G.mem_neighbors.mpr (G.flip edge),G.color_symm w v⟩
  have lastLen : last.length ≤ 3 := by
    have hh := List.length_erase_of_mem hc
    have he : all.length = G.deg w := by simp [all,deg]
    change last.length ≤ 3
    change last.length = all.length - 1 at hh
    omega
  have ein : ∃ e ∈ S, e.color = 0 ∧ e.next v = w ∧ e.next w = v := by
    cases sb : side v
    · let e : Swap V := ⟨v,w,0⟩
      have hh : e ∈ S := H.mem_schedule.mpr ⟨sb,edge,fp⟩
      exact ⟨e,hh,rfl,by simp [e,Swap.next],by simp [e,Swap.next,Ne.symm ab]⟩
    · have sw : side w = false := by
        have h := bi edge
        cases hh : side w <;> simp_all
      let e : Swap V := ⟨w,v,0⟩
      have hh : e ∈ S := H.mem_schedule.mpr ⟨sw,G.flip edge,by
        change f (G.color w v) = 0
        rw [G.color_symm w v]
        exact fp⟩
      exact ⟨e,hh,rfl,by simp [e,Swap.next,ab],by simp [e,Swap.next]⟩
  obtain ⟨e,he,ec,ev,ew⟩ := ein
  obtain ⟨P,T, split⟩ := split_member he
  have ord := H.schedule_pairwise side bi (G.proper_recolor f inj proper)
  have ho : (P ++ e :: T).Pairwise Swap.Before := by simpa only [← split] using ord
  have hep := List.pairwise_append.mp ho
  have het := List.pairwise_cons.mp hep.2.1
  have wait_vw (x : V) (hx : x = v ∨ x = w) :
      ∀ p ∈ P, p.next x = x := by
    intro p hp
    have u := hep.2.2 p hp e (by simp)
    have core : p.color = e.color := by have h := u.1; omega
    have ne : e.next x ≠ x := by
      rcases hx with rfl | rfl
      · simpa only [ev] using Ne.symm ab
      · simpa only [ew] using ab
    have ends : x = e.left ∨ x = e.right := by
      by_cases hl : x = e.left
      · exact Or.inl hl
      by_cases hr : x = e.right
      · exact Or.inr hr
      · exact False.elim (ne (by simp [Swap.next,hl,hr]))
    have ds := u.2 core
    rcases ends with rfl|rfl
    · simp [Swap.next,Ne.symm ds.1,Ne.symm ds.2.2.1]
    · simp [Swap.next,Ne.symm ds.2.1,Ne.symm ds.2.2.2]
  obtain ⟨posV,stillV⟩ := Swap.waits_prefix P v (wait_vw v (Or.inl rfl))
  obtain ⟨posW,stillW⟩ := Swap.waits_prefix P w (wait_vw w (Or.inr rfl))
  obtain ⟨M,L,ht,lo,hi⟩ := Swap.split_by_color T (bound+2) het.2
  have part := ht ▸ het.2
  have up : L.Pairwise Swap.Before := (List.pairwise_append.mp part).2.1
  have valid (g : Swap V) (hg : g ∈ T) :
      G.adj g.left g.right = true ∧ f (G.color g.left g.right) = g.color := by
    have hg' : g ∈ S := by rw [split]; exact List.mem_append.mpr (Or.inr (by simp [hg]))
    exact (H.mem_schedule.mp hg').2
  have rankClass (g : Swap V) (hg : g ∈ T) :
      (g.color < bound+2 ↔ G.color g.left g.right ∉ last) := by
    obtain ⟨ha,eq⟩ := valid g hg
    have hb : G.color g.left g.right ≤ bound := G.edge_color_le_bound ha
    rw [← eq]
    by_cases q : G.color g.left g.right = c
    · have nc : c ∉ last := List.Nodup.not_mem_erase (by
        change (all).Nodup
        change ((G.neighbors w).map (G.color w)).Pairwise (· ≠ ·)
        rw [List.pairwise_map]
        exact (G.nodup_neighbors w).imp_of_mem (fun hx hy hne hcol =>
          hne (proper (G.mem_neighbors.mp hx) (G.mem_neighbors.mp hy) hcol)))
      simp [q,fp,nc]
    · simp only [f,orderColor,if_neg q,if_neg (Nat.not_lt.mpr hb)]
      by_cases m : G.color g.left g.right ∈ last
      · simp [m] <;> omega
      · simp [m] <;> omega
  have high (g : Swap V) (hg : g ∈ L) : g.color ∈ last.map f := by
    have mem : g ∈ T := by rw [ht]; exact List.mem_append.mpr (Or.inr hg)
    have q : G.color g.left g.right ∈ last := Classical.byContradiction
      (fun hh => (Nat.not_lt.mpr (hi g hg)) ((rankClass g mem).mpr hh))
    exact List.mem_map.mpr ⟨_,q,(valid g mem).2⟩
  have waitW (g : Swap V) (hg : g ∈ M) : g.next w = w := by
    have mem : g ∈ T := by rw [ht]; exact List.mem_append.mpr (Or.inl hg)
    obtain ⟨ha,hcol⟩ := valid g mem
    have low := (rankClass g mem).mp (lo g hg)
    by_cases contact : w = g.left ∨ w = g.right
    · have hh : G.color g.left g.right ∈ all := by
        rcases contact with q|q
        · rw [← q] at ha ⊢
          exact List.mem_map.mpr ⟨_,G.mem_neighbors.mpr ha,rfl⟩
        · rw [← q] at ha ⊢
          exact List.mem_map.mpr ⟨_,G.mem_neighbors.mpr (G.flip ha),G.color_symm _ _⟩
      have ce : G.color g.left g.right = c := Classical.byContradiction
        (fun h => low ((List.mem_erase_of_ne h).mpr hh))
      have zero : g.color = e.color := by rw [← hcol,ce,fp,ec]
      have disj := (het.1 g mem).2 zero.symm
      have ew' : w = e.left ∨ w = e.right := by
        by_cases hl : w = e.left
        · exact Or.inl hl
        by_cases hr : w = e.right
        · exact Or.inr hr
        · exact False.elim (ab ((by simpa [Swap.next,hl,hr] using ew) : w = v).symm)
      rcases ew' with q|q
      · simp [Swap.next,q,disj.1,disj.2.1]
      · simp [Swap.next,q,disj.2.2.1,disj.2.2.2]
    · simp [Swap.next,not_or.mp contact]
  have small := Swap.first_swap_then_short e M L v (by simpa [ev] using Ne.symm ab)
    (by simpa [ev] using waitW) up (last.map f) high
  refine ⟨f,P,T,e,inj,split,stillV,stillW,posV,posW,ev,ew,?_⟩
  change (Swap.itinerary S v).length ≤ 4
  rw [split,Swap.itinerary_append,stillV,posV,List.nil_append,ht]
  simp only [List.length_map] at small
  omega

end Graph
end RainbowSix
