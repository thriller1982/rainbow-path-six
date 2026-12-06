import RainbowSix.Prefixes

namespace RainbowSix
namespace Graph

variable {V : Type} (G : Graph V)

/-- A walk whose successive edge colors are strictly increasing. -/
def OrderedWalk (p : List V) : Prop :=
  G.walk p ∧ (G.pathColors p).Pairwise (· < ·)

theorem orderedWalk_nodup {p : List V} (h : G.OrderedWalk p) :
    (G.pathColors p).Nodup :=
  h.2.imp Nat.ne_of_lt

theorem walk_split_at (A : List V) (x : V) (B : List V) :
    G.walk (A ++ x :: B) ↔ G.walk (A ++ [x]) ∧ G.walk (x :: B) := by
  induction A with
  | nil => simp [Graph.walk]
  | cons a A ih =>
    cases A with
    | nil => cases B <;> simp [Graph.walk]
    | cons b A =>
      change (G.adj a b = true ∧ G.walk ((b::A) ++ x::B)) ↔
        (G.adj a b = true ∧ G.walk ((b::A) ++ [x])) ∧ G.walk (x::B)
      rw [ih, and_assoc]

theorem colors_split_at (A : List V) (x : V) (B : List V) :
    G.pathColors (A ++ x :: B) = G.pathColors (A ++ [x]) ++ G.pathColors (x :: B) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    cases A with
    | nil => cases B <;> rfl
    | cons b A =>
      change G.color a b :: G.pathColors ((b::A) ++ x::B) =
        G.color a b :: (G.pathColors ((b::A) ++ [x]) ++ G.pathColors (x::B))
      rw [ih]

private theorem ordered_splice_one (A B C D : List V) (x y : V)
    (h₁ : G.OrderedWalk (A ++ x::y::B)) (h₂ : G.OrderedWalk (C ++ y::x::D)) :
    G.OrderedWalk (A ++ x::D) := by
  have w₁ := (G.walk_split_at A x (y::B)).mp h₁.1
  have w₂ := (G.walk_split_at C y (x::D)).mp h₂.1
  refine ⟨(G.walk_split_at A x D).mpr ⟨w₁.1,w₂.2.2⟩,?_⟩
  have cols₁ := h₁.2
  have cols₂ := h₂.2
  rw [G.colors_split_at A x (y::B)] at cols₁
  rw [G.colors_split_at C y (x::D)] at cols₂
  change (G.pathColors (A ++ [x]) ++ G.color x y :: G.pathColors (y::B)).Pairwise (· < ·) at cols₁
  change (G.pathColors (C ++ [y]) ++ G.color y x :: G.pathColors (x::D)).Pairwise (· < ·) at cols₂
  obtain ⟨pa,hb,ab⟩ := List.pairwise_append.mp cols₁
  obtain ⟨_,hd,_⟩ := List.pairwise_append.mp cols₂
  obtain ⟨cd,pd⟩ := List.pairwise_cons.mp hd
  rw [G.colors_split_at A x D]
  refine List.pairwise_append.mpr ⟨pa,pd,?_⟩
  intro i hi j hj
  have lo : i < G.color x y := ab i hi _ (List.mem_cons_self _ _)
  have hi' : G.color y x < j := cd j hj
  rw [G.color_symm y x] at hi'
  exact Nat.lt_trans lo hi'

/-- Remove the common opposite edge and exchange the suffixes. The two
new walks are still ordered by the color of that edge; vertices may repeat. -/
theorem ordered_opposite_splice (A B C D : List V) (x y : V)
    (h₁ : G.OrderedWalk (A ++ x::y::B)) (h₂ : G.OrderedWalk (C ++ y::x::D)) :
    G.OrderedWalk (A ++ x::D) ∧ G.OrderedWalk (C ++ y::B) :=
  ⟨G.ordered_splice_one A B C D x y h₁ h₂, G.ordered_splice_one C D A B y x h₂ h₁⟩

/-- Zero-based common edge positions i=A.length and j=C.length.
For a seven-step sender and a six-step receiver, i-2 ≤ j ≤ i+1. -/
theorem opposite_positions_six (A B C D : List V) (x y : V)
    (h₁ : G.OrderedWalk (A ++ x::y::B)) (h₂ : G.OrderedWalk (C ++ y::x::D))
    (l₁ : (A ++ x::y::B).length = 8) (l₂ : (C ++ y::x::D).length = 7)
    (cap : ∀ p : List V, G.walk p → (G.pathColors p).Nodup → p.length ≤ 8) :
    A.length ≤ C.length + 2 ∧ C.length ≤ A.length + 1 := by
  obtain ⟨s₁,s₂⟩ := G.ordered_opposite_splice A B C D x y h₁ h₂
  have w₁ := cap _ s₁.1 (G.orderedWalk_nodup s₁)
  have w₂ := cap _ s₂.1 (G.orderedWalk_nodup s₂)
  simp only [List.length_append, List.length_cons] at l₁ l₂ w₁ w₂
  omega

theorem orderedWalk_take {p : List V} (h : G.OrderedWalk p) (k : Nat) :
    G.OrderedWalk (p.take k) :=
  ⟨G.walk_take p k h.1, List.Pairwise.sublist (G.colors_take p k) h.2⟩

theorem orderedWalk_tail {v : V} {p : List V} (h : G.OrderedWalk (v::p)) :
    G.OrderedWalk p := by
  cases p with
  | nil => simp [OrderedWalk, Graph.walk, Graph.pathColors]
  | cons a q =>
    exact ⟨h.1.2,(List.pairwise_cons.mp h.2).2⟩

/-- Truncate a seven-step receiver to a contiguous six-step receiver. The
opposite edge remains in the list: delete the first vertex when C is nonempty,
otherwise take the initial seven vertices. -/
theorem opposite_receiver_six (C D : List V) (x y : V)
    (h : G.OrderedWalk (C ++ y::x::D)) (len : (C ++ y::x::D).length = 8) :
    ∃ C' D' : List V, G.OrderedWalk (C' ++ y::x::D') ∧
      (C' ++ y::x::D').length = 7 ∧
        ((C' ++ y::x::D') = (C ++ y::x::D).take 7 ∨
         (C' ++ y::x::D') = (C ++ y::x::D).tail) := by
  cases C with
  | nil =>
    have hp : G.OrderedWalk ((y::x::D).take 7) := G.orderedWalk_take h 7
    have ep : (y::x::D).take 7 = y::x::D.take 5 := rfl
    have length : (y::x::D).length = 8 := len
    refine ⟨[],D.take 5,ep ▸ hp,?_,Or.inl ep.symm⟩
    change (y::x::D.take 5).length = 7
    rw [← ep]
    rw [List.length_take]
    simp only [List.length_cons] at length ⊢
    rw [Nat.min_eq_left (by omega)]
  | cons a C =>
    have hp := G.orderedWalk_tail (v := a) (p := C ++ y::x::D) h
    refine ⟨C,D,hp,?_,Or.inr rfl⟩
    simp only [List.cons_append,List.length_cons] at len
    omega

end Graph
end RainbowSix


