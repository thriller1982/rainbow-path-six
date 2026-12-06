import RainbowSix.ArmCoverage
import RainbowSix.RootRealization
import RainbowSix.StarCoverage
import RainbowSix.TraceBound

namespace RainbowSix.Cert

open RainbowSix.Check

/-- An opposite ordered walk in the host is accepted for every arm plan
with the correct arm lengths, even after extending the incomplete star. -/
theorem oppositePlan_covers {n : Nat} {G : Graph (Vertex n)} {a b c d u w z : Vertex n}
    {as0 axes : List (Fin n)} {mask : Nat}
    (N : NormalizedSeven a b c d u w z as0 mask) (rev : Bool)
    (hp : G.Proper) (H : ¬ G.HasSix)
    (cube : ∀ {x y}, G.adj x y = true → CubeAdjacent x y)
    (A B C D : List (Vertex n)) (x y : Vertex n)
    (cut : sevenActualRoute w u a b c d z rev = A ++ x::y::B)
    (senderOrdered : G.OrderedWalk (A ++ x::y::B))
    (rcv : G.OrderedWalk (C ++ y::x::D))
    (plan : List Bool) (hc : plan.count true = C.length) (hd : plan.count false = D.length)
    {s : State} (R : Realization G a s axes (sevenRootColors G w u a b c d z rev))
    (grow : (seven mask rev).axes ≤ s.axes)
    (base : 7 ≤ s.colors)
    (keep : ∀ m < 2 ^ (seven mask rev).axes, decode a axes m = decode a as0 m)
    (left : (sevenRoute mask rev)[A.length]! < 2 ^ (seven mask rev).axes)
    (right : (sevenRoute mask rev)[A.length+1]! < 2 ^ (seven mask rev).axes)
    (bi : A.length < 7) :
    oppositePlan s (sevenRoute mask rev) A.length plan = true := by
  let f := sevenRootColors G w u a b c d z rev
  have ord : (G.pathColors (sevenActualRoute w u a b c d z rev)).Pairwise (· < ·) := by rw [cut]; exact senderOrdered.2
  obtain ⟨eqX,eqY,eqC⟩ := decode_seven_cut G N rev cut
  obtain ⟨armC,armD⟩ := G.orderedWalk_arms C D y x rcv
  rw [G.color_symm y x,eqC] at armC armD
  have win := initial_window s f A.length base bi
    (fun p q lt hq => (sevenRootColors_strict_iff ord (Nat.lt_trans lt hq) hq).mpr lt)
  have gr : 2 ^ (seven mask rev).axes ≤ 2 ^ s.axes := Nat.pow_le_pow_right (by decide) grow
  unfold oppositePlan
  apply finish_covers hp H (fun h => cube h) plan R win
    (Nat.lt_of_lt_of_le right gr) (Nat.lt_of_lt_of_le left gr) C.reverse D
  · rw [keep _ right,← eqY]
    exact armC
  · rw [keep _ left,← eqX]
    exact armD
  · simpa using hc
  · exact hd

/-- The irreducible finite obligations. For C only the two extreme placements
are needed: an interior position reduces to D by truncation. -/
structure FiniteCertificates
    (cPlan dPlan : Nat → Bool → Nat → Nat → List Bool) : Prop where
  cCounts : ∀ {w rev i j}, w ∈ tailEnds → i ∈ innerIndices rev →
    ((rev = false ∧ i = 4 ∧ j = 5) ∨ (rev = true ∧ i = 2 ∧ j = 0)) →
    (cPlan w rev i j).count true = j ∧ (cPlan w rev i j).count false = 5-j
  dCounts : ∀ {w rev i j}, w ∈ tailEnds → i ∈ innerIndices rev → 1 ≤ j → j ≤ 3 →
    (dPlan w rev i j).count true = j ∧ (dPlan w rev i j).count false = 4-j
  cFalse : ∀ {w rev i j}, w ∈ tailEnds → i ∈ innerIndices rev →
    ((rev = false ∧ i = 4 ∧ j = 5) ∨ (rev = true ∧ i = 2 ∧ j = 0)) →
    oppositePlan (seven w rev) (sevenRoute w rev) i (cPlan w rev i j) = false
  dFalse : ∀ {w rev i j}, w ∈ tailEnds → i ∈ innerIndices rev → 1 ≤ j → j ≤ 3 →
    fillStar w (starColors rev) (seven w rev) (fun s =>
      oppositePlan s (sevenRoute w rev) i (dPlan w rev i j)) = false

theorem extreme_or_interior (rev : Bool) (i j : Nat) (hi : i ∈ innerIndices rev)
    (hj : j ≤ 5) (lo : i ≤ j+2) (up : j ≤ i+1) :
    (1 ≤ j ∧ j ≤ 4) ∨
      ((rev = false ∧ i = 4 ∧ j = 5) ∨ (rev = true ∧ i = 2 ∧ j = 0)) := by
  by_cases hinter : 1 ≤ j ∧ j ≤ 4
  · exact Or.inl hinter
  · apply Or.inr
    cases rev <;> simp [innerIndices] at hi ⊢
    · rcases hi with rfl | rfl <;> omega
    · rcases hi with rfl | rfl <;> omega

end RainbowSix.Cert
