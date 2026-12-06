import RainbowSix.Discharge

namespace RainbowSix

structure Swap (V : Type) where
  left : V
  right : V
  color : Nat

structure Move (V : Type) where
  start : V
  finish : V
  color : Nat

namespace Swap

variable {V : Type} [DecidableEq V]

def next (e : Swap V) (x : V) : V :=
  if x = e.left then e.right else if x = e.right then e.left else x

theorem next_involutive (e : Swap V) (x : V) : e.next (e.next x) = x := by
  by_cases h : e.left = e.right
  · have hstay (z : V) : e.next z = z := by
      by_cases hz : z = e.right <;> simp [next, h, hz]
    simp only [hstay]
  · by_cases hx : x = e.left
    · subst x
      simp [next, Ne.symm h]
    · by_cases hy : x = e.right
      · subst x; simp [next, hx]
      · simp [next, hx, hy]

theorem next_injective (e : Swap V) {x y : V} (h : e.next x = e.next y) : x = y := by
  simpa only [e.next_involutive] using congrArg e.next h

theorem next_mem (e : Swap V) (L : List V) (hl : e.left ∈ L) (hr : e.right ∈ L)
    {x : V} (hx : x ∈ L) : e.next x ∈ L := by
  unfold next
  split
  · exact hr
  · split
    · exact hl
    · exact hx

theorem perm_next (e : Swap V) (L : List V) (nd : L.Nodup) (hl : e.left ∈ L)
    (hr : e.right ∈ L) : (L.map e.next).Perm L := by
  apply counting_perm_from_nodup
  · exact List.pairwise_map.mpr (nd.imp fun h₁ h₂ => h₁ (e.next_injective h₂))
  · exact nd
  · intro y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact e.next_mem L hl hr hx
    · intro hy
      exact List.mem_map.mpr ⟨e.next y, e.next_mem L hl hr hy, e.next_involutive y⟩

theorem next_moves (e : Swap V) (hne : e.left ≠ e.right) (x : V) :
    e.next x ≠ x ↔ x = e.left ∨ x = e.right := by
  by_cases h : x = e.left
  · subst x; simp [next, Ne.symm hne]
  · by_cases h' : x = e.right
    · subst x; simp [next, h, hne]
    · simp [next,h,h']

def itinerary : List (Swap V) → V → List (Move V)
  | [], _ => []
  | e::es, x =>
    let y := e.next x
    if x = y then itinerary es y else ⟨x,y,e.color⟩ :: itinerary es y

theorem sum_permutation {α : Type} (f : α → Nat) {s t : List α} (h : s.Perm t) :
    (s.map f).sum = (t.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sum_pointwise {α : Type} (L : List α) (f g : α → Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem indicator_sum (L : List V) (h : L.Nodup) {x : V} (hx : x ∈ L) :
    (L.map (fun y => if y = x then 1 else 0)).sum = 1 := by
  induction L with
  | nil => simp at hx
  | cons a r ih =>
    have hn := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with e | e
    · subst x
      have zeroSum : ∀ ys : List V, a ∉ ys → (ys.map (fun y => if y = a then 1 else 0)).sum = 0 := by
        intro ys
        induction ys with
        | nil => simp
        | cons b ys hj =>
          intro hb
          have he : b ≠ a := fun e => hb (List.mem_cons.mpr (Or.inl e.symm))
          have hr : a ∉ ys := fun q => hb (List.mem_cons_of_mem _ q)
          simp [he,hj hr]
      simp [zeroSum r hn.1]
    · have he : a ≠ x := fun q => hn.1 (q.symm ▸ e)
      simp [he, ih hn.2 e]

theorem sum_itineraries (L : List V) (nd : L.Nodup) (S : List (Swap V))
    (h : ∀ e ∈ S, e.left ∈ L ∧ e.right ∈ L ∧ e.left ≠ e.right) :
    (L.map (fun x => (itinerary S x).length)).sum = 2 * S.length := by
  induction S with
  | nil =>
    clear nd h
    simp only [itinerary, List.length_nil, Nat.mul_zero]
    induction L with
    | nil => rfl
    | cons a L ih => simp [ih]
  | cons e es ih =>
    obtain ⟨hl,hr,he⟩ := h e (List.mem_cons_self _ _)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := sum_permutation (fun v => (itinerary es v).length) (e.perm_next L nd hl hr)
    rw [List.map_map] at hp
    have hlc := indicator_sum L nd hl
    have hrc := indicator_sum L nd hr
    have hf (x : V) : (itinerary (e::es) x).length =
        (if x = e.left then 1 else 0) + (if x = e.right then 1 else 0) + (itinerary es (e.next x)).length := by
      rw [itinerary]
      by_cases hx : x = e.left
      · subst x; simp [next,he,Nat.add_comm]
      · by_cases hy : x = e.right
        · subst x; simp [next,hx,Ne.symm he,Nat.add_comm]
        · simp [next,hx,hy]
    rw [show (fun x => (itinerary (e::es) x).length) = _ from funext hf, sum_pointwise,
      sum_pointwise, hlc, hrc] 
    simp only [Function.comp_def] at hp
    rw [hp,ht]
    simp only [List.length_cons]
    omega


/-- The current position of the chip that started at x after the schedule. -/
def position : List (Swap V) → V → V
  | [], x => x
  | e :: es, x => position es (e.next x)

theorem position_injective (S : List (Swap V)) {x y : V}
    (h : position S x = position S y) : x = y := by
  induction S generalizing x y with
  | nil => exact h
  | cons e es ih => exact e.next_injective (ih h)

theorem position_mem (L : List V) (S : List (Swap V))
    (h : ∀ e ∈ S, e.left ∈ L ∧ e.right ∈ L) {x : V} (hx : x ∈ L) :
    position S x ∈ L := by
  induction S generalizing x with
  | nil => exact hx
  | cons e es ih =>
    have he := h e (List.mem_cons_self _ _)
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) (e.next_mem L he.1 he.2 hx)

theorem perm_position (L : List V) (nd : L.Nodup) (S : List (Swap V))
    (h : ∀ e ∈ S, e.left ∈ L ∧ e.right ∈ L) : (L.map (position S)).Perm L := by
  induction S with
  | nil => simp [position]
  | cons e es ih =>
    have he := h e (List.mem_cons_self _ _)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hmap : L.map (position (e :: es)) = (L.map e.next).map (position es) := by
      simp [List.map_map, position, Function.comp_def]
    rw [hmap]
    exact ((e.perm_next L nd he.1 he.2).map _).trans ht

theorem itinerary_append (S T : List (Swap V)) (x : V) :
    itinerary (S ++ T) x = itinerary S x ++ itinerary T (position S x) := by
  induction S generalizing x with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append, itinerary, position]
    split
    · exact ih (e.next x)
    · exact congrArg (List.cons _) (ih (e.next x))

/-- At the next exchange, the itinerary contains the oriented move between
the prefix itinerary and the tail itinerary. -/
theorem itinerary_at_swap (S T : List (Swap V)) (e : Swap V) (x : V)
    (hmove : e.next (position S x) ≠ position S x) :
    itinerary (S ++ e :: T) x = itinerary S x ++
      ⟨position S x, e.next (position S x), e.color⟩ :: itinerary T (e.next (position S x)) := by
  rw [itinerary_append]
  simp only [itinerary, Ne.symm hmove, if_false]

/-- There is exactly one chip moving in the opposite direction in a nonstationary
exchange. The result states its original vertex and both positions at the exchange. -/
theorem unique_partner (L : List V) (nd : L.Nodup) (S : List (Swap V))
    (h : ∀ q ∈ S, q.left ∈ L ∧ q.right ∈ L) (e : Swap V)
    (hl : e.left ∈ L) (hr : e.right ∈ L) {x : V} (hx : x ∈ L)
    (hm : e.next (position S x) ≠ position S x) :
    ∃ y, y ∈ L ∧ y ≠ x ∧ position S y = e.next (position S x) ∧
      e.next (position S y) = position S x ∧
      ∀ z, position S z = e.next (position S x) → z = y := by
  have hp := position_mem L S h hx
  have he := e.next_mem L hl hr hp
  have hm' := (perm_position L nd S h).mem_iff.mpr he
  obtain ⟨y,hy,hypos⟩ := List.mem_map.mp hm'
  have hyx : y ≠ x := fun q => hm ((q ▸ hypos).symm)
  exact ⟨y, hy, hyx, hypos, by rw [hypos, next_involutive],
    fun z hz => position_injective S (hz.trans hypos.symm)⟩

end Swap
end RainbowSix
