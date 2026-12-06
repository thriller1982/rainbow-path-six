import RainbowSix.Graph

namespace RainbowSix
namespace Graph

variable {V : Type} (G : Graph V)

theorem walk_prefix (p q : List V) (h : G.walk (p ++ q)) : G.walk p := by
  induction p with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t =>
      exact ⟨h.1, ih h.2⟩

theorem colors_prefix (p q : List V) :
    (G.pathColors p).Sublist (G.pathColors (p ++ q)) := by
  induction p with
  | nil => exact List.nil_sublist _
  | cons a t ih =>
    cases t with
    | nil => exact List.nil_sublist _
    | cons b t => exact ih.cons₂ _

theorem walk_take (p : List V) (k : Nat) (h : G.walk p) : G.walk (p.take k) := by
  apply G.walk_prefix (p.take k) (p.drop k)
  simpa only [List.take_append_drop] using h

theorem colors_take (p : List V) (k : Nat) :
    (G.pathColors (p.take k)).Sublist (G.pathColors p) := by
  have h := G.colors_prefix (p.take k) (p.drop k)
  simpa only [List.take_append_drop] using h

/-- If no rainbow walk has exactly k vertices, none has k or more.
No assumption of vertex injectivity is used for this prefix implication. -/
theorem rainbow_walk_bound (k : Nat)
    (absent : ∀ p : List V, p.length = k → G.walk p → (G.pathColors p).Nodup → False)
    (p : List V) (hw : G.walk p) (hc : (G.pathColors p).Nodup) : p.length < k := by
  by_cases h : k ≤ p.length
  · have hl : (p.take k).length = k := by simp [Nat.min_eq_left h]
    exact False.elim (absent _ hl (G.walk_take p k hw) (List.Pairwise.sublist (G.colors_take p k) hc))
  · omega

end Graph
end RainbowSix
