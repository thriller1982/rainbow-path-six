/- Adapted from the local rainbow-path-six-lab geometry development. -/
import Init

namespace RainbowSix

abbrev Vertex (n : Nat) := Fin n → Bool

def flip {n : Nat} (i : Fin n) (x : Vertex n) : Vertex n :=
  fun j => if j = i then !(x j) else x j

def CubeAdjacent {n : Nat} (x y : Vertex n) : Prop :=
  ∃ i : Fin n, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

theorem flip_of_cubeAdjacent {n : Nat} {x y : Vertex n}
    (h : CubeAdjacent x y) : ∃ i, y = flip i x := by
  obtain ⟨i,hi,rest⟩ := h
  refine ⟨i,?_⟩
  funext j
  by_cases e : j = i
  · subst j
    simp only [flip, if_pos rfl]
    cases hx : x i <;> cases hy : y i <;> simp_all
  · simp [flip,e,(rest j e).symm]

theorem flip_twice {n : Nat} (i : Fin n) (x : Vertex n) : flip i (flip i x) = x := by
  funext j
  by_cases e : j = i <;> simp [flip,e]

def travel {n : Nat} : Vertex n → List (Fin n) → Vertex n
  | x, [] => x
  | x, i::is => travel (flip i x) is

def trace {n : Nat} : Vertex n → List (Fin n) → List (Vertex n)
  | x, [] => [x]
  | x, i::is => x :: trace (flip i x) is

theorem travel_bit {n : Nat} (x : Vertex n) (l : List (Fin n)) (j : Fin n) :
    travel x l j = if l.count j % 2 = 0 then x j else !(x j) := by
  induction l generalizing x with
  | nil => simp [travel]
  | cons i l ih =>
    rw [travel, ih]
    by_cases h : j = i
    · subst i
      rw [List.count_cons_self]
      simp only [flip, if_pos rfl]
      by_cases e : l.count j % 2 = 0
      · have ho : (l.count j + 1) % 2 ≠ 0 := by omega
        simp [e,ho]
      · have he : (l.count j + 1) % 2 = 0 := by omega
        simp [e,he]
    · simp [flip,h,List.count_cons_of_ne h]

theorem counts_even_of_closed {n : Nat} {x : Vertex n} {l : List (Fin n)}
    (h : travel x l = x) (j : Fin n) : l.count j % 2 = 0 := by
  have v := congrArg (fun y : Vertex n => y j) h
  change travel x l j = x j at v
  rw [travel_bit] at v
  by_cases e : l.count j % 2 = 0
  · exact e
  · simp only [e, if_false] at v
    cases hx : x j <;> simp_all

theorem closed_of_counts_even {n : Nat} {x : Vertex n} {l : List (Fin n)}
    (h : ∀ j, l.count j % 2 = 0) : travel x l = x := by
  funext j
  simp [travel_bit,h j]

/-- Pair the first occurrence of a direction with a second occurrence and recurse. -/
theorem even_cover {α : Type} [DecidableEq α] (l : List α)
    (h : ∀ j, l.count j % 2 = 0) :
    ∃ support : List α, support.Nodup ∧ (∀ j, j ∈ l ↔ j ∈ support) ∧
      2 * support.length ≤ l.length ∧ l.length % 2 = 0 := by
  have aux : ∀ m (p : List α), p.length = m → (∀ j, p.count j % 2 = 0) →
      ∃ s : List α, s.Nodup ∧ (∀ j, j ∈ p ↔ j ∈ s) ∧
        2 * s.length ≤ p.length ∧ p.length % 2 = 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro p hp ev
      cases p with
      | nil =>
        exact ⟨[], by simp⟩
      | cons a t =>
        have e := ev a
        rw [List.count_cons_self] at e
        have hcnt : 0 < t.count a := by omega
        have ha : a ∈ t := List.count_pos_iff.mp hcnt
        have len := List.length_erase_of_mem ha
        have lpos := List.length_pos_of_mem ha
        have hsmall : (t.erase a).length < m := by
          simp only [List.length_cons] at hp
          omega
        have hev (j : α) : (t.erase a).count j % 2 = 0 := by
          by_cases hj : j = a
          · subst j
            rw [List.count_erase_self]
            omega
          · rw [List.count_erase_of_ne hj]
            simpa [List.count_cons_of_ne hj] using ev j
        obtain ⟨s,hs,hm,hl,he⟩ := ih _ hsmall (t.erase a) rfl hev
        have ht (j : α) (hj : j ≠ a) : j ∈ a :: t ↔ j ∈ s := by
          rw [← hm j]
          simp [List.mem_erase_of_ne hj,hj]
        have e2 : (a :: t).length % 2 = 0 := by
          simp only [List.length_cons]
          omega
        by_cases has : a ∈ s
        · refine ⟨s,hs,?_,?_,e2⟩
          · intro j
            by_cases hj : j = a
            · subst j; simp [has]
            · exact ht j hj
          · simp only [List.length_cons]
            omega
        · refine ⟨a :: s,List.nodup_cons.mpr ⟨has,hs⟩,?_,?_,e2⟩
          · intro j
            by_cases hj : j = a
            · subst j; simp
            · simpa [hj] using ht j hj
          · simp only [List.length_cons]
            omega
  exact aux l.length l rfl h

/-- All trace vertices agree with the base outside the direction list. -/
theorem trace_bit_fixed {n : Nat} {x : Vertex n} {l : List (Fin n)}
    {j : Fin n} (hj : j ∉ l) {y : Vertex n} (hy : y ∈ trace x l) : y j = x j := by
  induction l generalizing x with
  | nil =>
    have e : y = x := by simpa [trace] using hy
    rw [e]
  | cons i l ih =>
    simp only [trace,List.mem_cons] at hy hj
    rcases hy with he | he
    · rw [he]
    · have hnot : j ≠ i := fun e => hj (Or.inl e)
      rw [ih (fun h => hj (Or.inr h)) he]
      simp [flip,hnot]

/-- A closed walk of length six is contained in a face with at most three free coordinates. -/
theorem six_closed_face {n : Nat} {x : Vertex n} {l : List (Fin n)} (len : l.length = 6)
    (closed : travel x l = x) :
    ∃ support : List (Fin n), support.Nodup ∧ support.length ≤ 3 ∧
      ∀ y ∈ trace x l, ∀ j ∉ support, y j = x j := by
  obtain ⟨s,hs,hm,hl,_⟩ := even_cover l (counts_even_of_closed closed)
  refine ⟨s,hs,by omega,?_⟩
  intro y hy j hj
  exact trace_bit_fixed (fun h => hj ((hm j).mp h)) hy

/-- Four-cycle directions alternate; the two non-backtracking conditions
are automatic for the first three edges of a simple four-cycle. -/
theorem square_opposites {n : Nat} {x : Vertex n} {a b c d : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (closed : travel x [a,b,c,d] = x) :
    a = c ∧ b = d := by
  have ea := counts_even_of_closed closed a
  have eb := counts_even_of_closed closed b
  have hac : a = c := by
    apply Classical.byContradiction
    intro h
    have ad : a = d := by
      apply Classical.byContradiction
      intro hd
      simp [List.count_cons_of_ne,hab,h,hd] at ea
    subst d
    simp [List.count_cons_of_ne,Ne.symm hab,hbc] at eb
  subst c
  refine ⟨rfl,?_⟩
  apply Classical.byContradiction
  intro bd
  simp [List.count_cons_of_ne,Ne.symm hab,bd] at eb

end RainbowSix
