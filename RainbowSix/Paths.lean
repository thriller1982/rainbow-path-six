/- Adapted from the local rainbow-path-six-lab geometry development. -/
import RainbowSix.Geometry

namespace RainbowSix

theorem length_le_of_nodup_contained {V : Type} [DecidableEq V]
    {l r : List V} (hn : l.Nodup) (hs : ∀ {x}, x ∈ l → x ∈ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a t ih =>
    have ha := hs (List.mem_cons_self a t)
    have hlen := List.length_erase_of_mem ha
    obtain ⟨hne, ht⟩ := List.nodup_cons.mp hn
    have hsub : ∀ {x}, x ∈ t → x ∈ r.erase a := by
      intro x hx
      have ne : x ≠ a := fun e => hne (e ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (hs (List.mem_cons_of_mem _ hx))
    have hh := ih ht hsub
    rw [hlen] at hh
    exact Nat.add_le_of_le_sub (List.length_pos_of_mem ha) hh

theorem no_closed_with_many_coordinates {n : Nat} (x : Vertex n)
    (dirs coords : List (Fin n)) (nodup : coords.Nodup)
    (sub : ∀ i ∈ coords, i ∈ dirs) (hlen : dirs.length < 2 * coords.length) :
    x ≠ travel x dirs := by
  intro closed
  obtain ⟨s,_hs,hm,hl,_he⟩ := even_cover dirs (counts_even_of_closed closed.symm)
  have hc := length_le_of_nodup_contained nodup (fun {i} hi => (hm i).mp (sub i hi))
  omega

theorem odd_no_return {n : Nat} (x : Vertex n) (l : List (Fin n))
    (h : l.length % 2 = 1) : x ≠ travel x l := by
  intro hc
  obtain ⟨_,_,_,_,he⟩ := even_cover l (counts_even_of_closed hc.symm)
  omega

theorem two_no_return {n : Nat} (x : Vertex n) {a b : Fin n} (h : a ≠ b) :
    x ≠ travel x [a,b] := by
  intro hc
  have he := counts_even_of_closed hc.symm a
  simp [List.count_cons_of_ne h] at he

theorem four_no_return {n : Nat} (x : Vertex n) {a b c d : Fin n}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : x ≠ travel x [a,b,c,d] :=
  no_closed_with_many_coordinates x [a,b,c,d] [a,b,c]
    (by simp [List.nodup_cons,ab,ac,bc])
    (by simp) (by simp)

theorem six_no_return {n : Nat} (x : Vertex n) {a b c d e f : Fin n}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    x ≠ travel x [a,b,c,d,e,f] :=
  no_closed_with_many_coordinates x [a,b,c,d,e,f] [a,b,c,d]
    (by simp [List.nodup_cons,ab,ac,ad,bc,bd,cd])
    (by simp) (by simp)

theorem four_trace_simple {n : Nat} (x : Vertex n) {a b c d : Fin n}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (cd : c ≠ d) :
    (trace x [a,b,c,d]).Nodup := by
  let x1 := flip a x
  let x2 := flip b x1
  let x3 := flip c x2
  let x4 := flip d x3
  have h01 : x ≠ x1 := odd_no_return x [a] (by simp)
  have h02 : x ≠ x2 := two_no_return x ab
  have h03 : x ≠ x3 := odd_no_return x [a,b,c] (by simp)
  have h04 : x ≠ x4 := four_no_return x ab ac bc
  have h12 : x1 ≠ x2 := odd_no_return x1 [b] (by simp)
  have h13 : x1 ≠ x3 := two_no_return x1 bc
  have h14 : x1 ≠ x4 := odd_no_return x1 [b,c,d] (by simp)
  have h23 : x2 ≠ x3 := odd_no_return x2 [c] (by simp)
  have h24 : x2 ≠ x4 := two_no_return x2 cd
  have h34 : x3 ≠ x4 := odd_no_return x3 [d] (by simp)
  change [x,x1,x2,x3,x4].Nodup
  simp [List.nodup_cons,h01,h02,h03,h04,h12,h13,h14,h23,h24,h34]

theorem six_trace_simple {n : Nat} (x : Vertex n) {a b c d e f : Fin n}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ce : c ≠ e) (de : d ≠ e) (ef : e ≠ f) :
    (trace x [a,b,c,d,e,f]).Nodup := by
  let x1 := flip a x
  let x2 := flip b x1
  let x3 := flip c x2
  let x4 := flip d x3
  let x5 := flip e x4
  let x6 := flip f x5
  have h01 : x ≠ x1 := odd_no_return x [a] (by simp)
  have h02 : x ≠ x2 := two_no_return x ab
  have h03 : x ≠ x3 := odd_no_return x [a,b,c] (by simp)
  have h04 : x ≠ x4 := four_no_return x ab ac bc
  have h05 : x ≠ x5 := odd_no_return x [a,b,c,d,e] (by simp)
  have h06 : x ≠ x6 := six_no_return x ab ac ad bc bd cd
  have h12 : x1 ≠ x2 := odd_no_return x1 [b] (by simp)
  have h13 : x1 ≠ x3 := two_no_return x1 bc
  have h14 : x1 ≠ x4 := odd_no_return x1 [b,c,d] (by simp)
  have h15 : x1 ≠ x5 := four_no_return x1 bc bd cd
  have h16 : x1 ≠ x6 := odd_no_return x1 [b,c,d,e,f] (by simp)
  have h23 : x2 ≠ x3 := odd_no_return x2 [c] (by simp)
  have h24 : x2 ≠ x4 := two_no_return x2 cd
  have h25 : x2 ≠ x5 := odd_no_return x2 [c,d,e] (by simp)
  have h26 : x2 ≠ x6 := four_no_return x2 cd ce de
  have h34 : x3 ≠ x4 := odd_no_return x3 [d] (by simp)
  have h35 : x3 ≠ x5 := two_no_return x3 de
  have h36 : x3 ≠ x6 := odd_no_return x3 [d,e,f] (by simp)
  have h45 : x4 ≠ x5 := odd_no_return x4 [e] (by simp)
  have h46 : x4 ≠ x6 := two_no_return x4 ef
  have h56 : x5 ≠ x6 := odd_no_return x5 [f] (by simp)
  change [x,x1,x2,x3,x4,x5,x6].Nodup
  simp [List.nodup_cons,h01,h02,h03,h04,h05,h06,h12,h13,h14,h15,h16,h23,h24,h25,h26,h34,h35,h36,h45,h46,h56]


/-- The sole possible collision on a fresh fifth step is closing the
four-cycle after the first edge, and its two opposite directions are forced. -/
theorem five_trace_simple_unless {n : Nat} (x : Vertex n) {a b c d e : Fin n}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (cd : c ≠ d) (de : d ≠ e)
    (guard : d ≠ b ∨ e ≠ c) : (trace x [a,b,c,d,e]).Nodup := by
  let x1 := flip a x
  let x2 := flip b x1
  let x3 := flip c x2
  let x4 := flip d x3
  let x5 := flip e x4
  have h05 : x ≠ x5 := odd_no_return x [a,b,c,d,e] (by simp)
  have h15 : x1 ≠ x5 := by
    intro h
    obtain ⟨hb,he⟩ := square_opposites bc cd (show travel x1 [b,c,d,e] = x1 from h.symm)
    exact guard.elim (fun h => h hb.symm) (fun h => h he.symm)
  have h25 : x2 ≠ x5 := odd_no_return x2 [c,d,e] (by simp)
  have h35 : x3 ≠ x5 := two_no_return x3 de
  have h45 : x4 ≠ x5 := odd_no_return x4 [e] (by simp)
  have base := four_trace_simple x ab ac bc cd
  change [x,x1,x2,x3,x4].Nodup at base
  change [x,x1,x2,x3,x4,x5].Nodup
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,not_false_eq_true,and_true] at base ⊢
  exact ⟨⟨base.1.1,base.1.2.1,base.1.2.2.1,base.1.2.2.2,h05⟩,
    ⟨base.2.1.1,base.2.1.2.1,base.2.1.2.2,h15⟩,
    ⟨base.2.2.1.1,base.2.2.1.2,h25⟩,⟨base.2.2.2,h35⟩,h45⟩

/-- If the fourth move repeats the second, the first direction survives
and the two changed bits are exactly the first and third directions. -/
theorem first_direction_survives {n : Nat} (x : Vertex n) {a b c : Fin n}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (i : Fin n) :
    (travel x [a,b,c,b] i ≠ x i) ↔ i = a ∨ i = c := by
  rw [travel_bit]
  by_cases ia : i = a
  · subst i
    simp [List.count_cons_of_ne,ab,ac]
  by_cases ic : i = c
  · subst i
    simp [List.count_cons_of_ne,Ne.symm bc,ia]
  by_cases ib : i = b
  · subst i; simp [List.count_cons_of_ne,ia,ic]
  · simp [List.count_cons_of_ne,ia,ic,ib]


/-- Two distinct coordinate squares sharing direction a have a simple
outer six-cycle, using b,a,b,c,a,c around their union. -/
theorem adjacent_squares_outer {n : Nat} (x : Vertex n) {a b c : Fin n}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    travel x [b,a,b,c,a,c] = x ∧ (trace x [b,a,b,c,a]).Nodup := by
  constructor
  · apply closed_of_counts_even
    intro i
    by_cases ia : i = a
    · subst i; simp [List.count_cons_of_ne,ab,ac]
    by_cases ib : i = b
    · subst i; simp [List.count_cons_of_ne,ia,bc]
    by_cases ic : i = c
    · subst i; simp [List.count_cons_of_ne,ia,Ne.symm bc]
    · simp [List.count_cons_of_ne,ia,ib,ic]
  · let x1 := flip b x
    let x2 := flip a x1
    let x3 := flip b x2
    let x4 := flip c x3
    let x5 := flip a x4
    have h01 : x ≠ x1 := odd_no_return x [b] (by simp)
    have h02 : x ≠ x2 := two_no_return x (Ne.symm ab)
    have h03 : x ≠ x3 := odd_no_return x [b,a,b] (by simp)
    have h04 : x ≠ x4 := by
      intro h
      have hh := counts_even_of_closed (show travel x [b,a,b,c] = x from h.symm) a
      simp [List.count_cons_of_ne,ab,ac] at hh
    have h05 : x ≠ x5 := odd_no_return x [b,a,b,c,a] (by simp)
    have h12 : x1 ≠ x2 := odd_no_return x1 [a] (by simp)
    have h13 : x1 ≠ x3 := two_no_return x1 ab
    have h14 : x1 ≠ x4 := odd_no_return x1 [a,b,c] (by simp)
    have h15 : x1 ≠ x5 := four_no_return x1 ab ac bc
    have h23 : x2 ≠ x3 := odd_no_return x2 [b] (by simp)
    have h24 : x2 ≠ x4 := two_no_return x2 bc
    have h25 : x2 ≠ x5 := odd_no_return x2 [b,c,a] (by simp)
    have h34 : x3 ≠ x4 := odd_no_return x3 [c] (by simp)
    have h35 : x3 ≠ x5 := two_no_return x3 (Ne.symm ac)
    have h45 : x4 ≠ x5 := odd_no_return x4 [a] (by simp)
    change [x,x1,x2,x3,x4,x5].Nodup
    simp [List.nodup_cons,h01,h02,h03,h04,h05,h12,h13,h14,h15,h23,h24,h25,h34,h35,h45]

end RainbowSix
