import RainbowSix.Counting

namespace RainbowSix

structure Chip where
  length : Nat
  received : Nat
  deriving Repr

namespace Chip

def sent (t : Chip) : Nat := if t.length = 7 then 2 else 0
def capacity (t : Chip) : Nat := if t.length ≤ 5 then 2 * (6 - t.length) else 0

theorem capacity_identity (t : Chip) (h : t.length ≤ 7) :
    2 * t.length + t.capacity = 12 + t.sent := by
  unfold capacity sent
  split <;> split <;> omega

theorem short_capacity (t : Chip) (h : t.length ≤ 4) (q : t.received ≤ t.length) :
    t.received ≤ t.capacity := by simp [capacity, show t.length ≤ 5 by omega]; omega

theorem five_capacity (t : Chip) (h : t.length = 5) (q : t.received ≤ 2) :
    t.received ≤ t.capacity := by simpa [capacity, h]

theorem strict_first_step (t : Chip) (h : t.length ≤ 4) (q : t.received < t.length) :
    t.received < t.capacity := by simp [capacity, show t.length ≤ 5 by omega]; omega

end Chip

theorem sum_bound_with_strict {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) (w : ∃ x ∈ xs, f x < g x) :
    (xs.map f).sum < (xs.map g).sum := by
  have le_all : ∀ ys : List α, (∀ x ∈ ys, f x ≤ g x) → (ys.map f).sum ≤ (ys.map g).sum := by
    intro ys
    induction ys with
    | nil => simp
    | cons a ys ih =>
      intro h
      have h₁ := h a (List.mem_cons_self _ _)
      have h₂ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons]
      omega
  induction xs with
  | nil => simp at w
  | cons a xs ih =>
    have h₁ := h a (List.mem_cons_self _ _)
    have ht (x : α) (hx : x ∈ xs) := h x (List.mem_cons_of_mem _ hx)
    rcases w with ⟨x, hx, hw⟩
    rcases List.mem_cons.mp hx with e | hx
    · subst x
      have h₂ := le_all xs ht
      simp only [List.map_cons, List.sum_cons]
      omega
    · have h₂ := ih ht ⟨x,hx,hw⟩
      simp only [List.map_cons, List.sum_cons]
      omega

theorem discharge (chips : List Chip)
    (bound : ∀ t ∈ chips, t.length ≤ 7)
    (accounts : (chips.map Chip.received).sum = (chips.map Chip.sent).sum)
    (capacity : ∀ t ∈ chips, t.received ≤ t.capacity)
    (strict : ∃ t ∈ chips, t.received < t.capacity) :
    (chips.map Chip.length).sum < 6 * chips.length := by
  have h := sum_bound_with_strict chips Chip.received Chip.capacity capacity strict
  have balance : 2 * (chips.map Chip.length).sum + (chips.map Chip.capacity).sum =
      12 * chips.length + (chips.map Chip.sent).sum := by
    clear h accounts capacity strict
    induction chips with
    | nil => simp
    | cons a r ih =>
      have h₁ := Chip.capacity_identity a (bound a (List.mem_cons_self _ _))
      have h₂ := ih (fun t ht => bound t (List.mem_cons_of_mem _ ht))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  omega

theorem no_seven_deficit (lengths : List Nat) (bound : ∀ l ∈ lengths, l ≤ 6)
    (strict : ∃ l ∈ lengths, l ≤ 5) : lengths.sum < 6 * lengths.length := by
  have h := sum_bound_with_strict lengths id (fun _ => 6) bound
    (by obtain ⟨l,hl,hh⟩ := strict; exact ⟨l,hl,by change l < 6; omega⟩)
  have he : (lengths.map (fun _ => 6)).sum = 6 * lengths.length := by
    clear h bound strict
    induction lengths with
    | nil => simp
    | cons l r ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  simpa only [List.map_id, he] using h

theorem edge_bound_of_ledger (chips : List Chip) (m n : Nat)
    (card : chips.length = n) (moves : (chips.map Chip.length).sum = 2*m)
    (bound : ∀ t ∈ chips, t.length ≤ 7)
    (accounts : (chips.map Chip.received).sum = (chips.map Chip.sent).sum)
    (capacity : ∀ t ∈ chips, t.received ≤ t.capacity)
    (strict : ∃ t ∈ chips, t.received < t.capacity) : m ≤ 3*n-1 := by
  have h := discharge chips bound accounts capacity strict
  omega

namespace Graph

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem no_edges_with_one_vertex (G : Graph V) (hlen : G.vertices.length = 1) : G.degreeSum = 0 := by
  cases h : G.vertices with
  | nil => simp [h] at hlen
  | cons x xs =>
    have ht : xs = [] := by simpa [h] using hlen
    simp [degreeSum, deg, neighbors, h, ht, G.loopless]

theorem peel_four_core (P : Graph V → Prop)
    (closed : ∀ G v, P G → P (G.erase v))
    (bound : ∀ G, P G → G.vertices ≠ [] → (∀ v ∈ G.vertices, 4 ≤ G.deg v) →
      G.degreeSum < 6 * G.vertices.length)
    (G : Graph V) (hP : P G) (hne : G.vertices ≠ []) : G.degreeSum < 6 * G.vertices.length := by
  have aux : ∀ n (J : Graph V), J.vertices.length = n → P J → J.vertices ≠ [] →
      J.degreeSum < 6 * J.vertices.length := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro J hn hp hne
      by_cases h : ∀ v ∈ J.vertices, 4 ≤ J.deg v
      · exact bound J hp hne h
      · have hv : ∃ v, v ∈ J.vertices ∧ J.deg v < 4 := by
          apply Classical.byContradiction
          intro hh
          apply h
          intro v hv
          by_cases h' : J.deg v < 4
          · exact False.elim (hh ⟨v,hv,h'⟩)
          · omega
        obtain ⟨v,hv,hd⟩ := hv
        have hcard := erase_card_succ J hv
        have hsum := degreeSum_erase_add J hv
        by_cases hempty : (J.erase v).vertices = []
        · have hz : J.vertices.length = 1 := by rw [hempty] at hcard; exact hcard.symm
          rw [no_edges_with_one_vertex J hz, hz]
          decide
        · have hh := ih (J.erase v).vertices.length (by omega) (J.erase v) rfl (closed J v hp) hempty
          omega
  exact aux _ G rfl hP hne

omit [DecidableEq V] in
theorem edge_bound_from_degree_sum (G : Graph V) (m : Nat) (h : G.degreeSum = 2*m)
    (lt : G.degreeSum < 6*G.vertices.length) : m ≤ 3*G.vertices.length - 1 := by omega

end Graph
end RainbowSix
