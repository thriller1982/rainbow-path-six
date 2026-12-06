import RainbowSix.Realization
import RainbowSix.Timeline

namespace RainbowSix.Cert

open RainbowSix.Check

structure Window (s : State) (f : Nat → Nat) (b r low high : Nat) (used : List Nat) : Prop where
  baseColors : 7 ≤ s.colors
  order : ∀ i j, i < j → j < 7 → f i < f j
  bsmall : b < 7
  rsmall : r < 7
  blo : low ≤ f b
  rhi : f r ≤ high
  orderedWindow : low ≤ high
  usedBounds : ∀ c ∈ used, c < s.colors
  usedBetween : ∀ c ∈ used, low ≤ f c ∧ f c ≤ high

theorem window_step {n : Nat} {G : Graph (Vertex n)} {root : Vertex n}
    {s : State} {axes : List (Fin n)} {f : Nat → Nat}
    (R : Realization G root s axes f) {b r low high : Nat} {used : List Nat}
    (W : Window s f b r low high used)
    {u : Nat} {v : Vertex n} {actual : Nat} {m : Move}
    {ys : List (Fin n)} {f' : Nat → Nat}
    (X : Extension R u v actual m ys f') (back : Bool)
    (hlt : if back then actual < low else high < actual) :
    eligible back (if back then b else r) used m.color = true ∧
    Window (moveState s u m) f' (if back then moveBound b m else b)
      (if back then r else moveBound r m) (if back then actual else low)
      (if back then high else actual) (m.color::used) := by
  have stable (i : Nat) (hi : i < 7) := X.keepsC i (by have := W.baseColors; omega)
  have ord (i j : Nat) (hij : i < j) (hj : j < 7) : f' i < f' j := by
    rw [stable i (by omega),stable j hj]
    exact W.order i j hij hj
  have unused : m.color ∉ used := by
    intro hm
    obtain ⟨hl,hh⟩ := W.usedBetween _ hm
    have eq := (X.keepsC _ (W.usedBounds _ hm)).symm.trans X.color
    cases back <;> simp only [Bool.false_eq_true, if_false, if_true, if_pos rfl] at hlt <;> omega
  have less (hc : m.color < 7) (h : actual < low) : m.color < b := by
    have hf := W.blo
    have hb := W.bsmall
    have he := X.color
    have eq := stable b hb
    by_cases q : b < m.color
    · have hhh := ord b m.color q hc
      omega
    · by_cases eq' : m.color = b
      · rw [eq'] at he
        omega
      · omega
  have more (hc : m.color < 7) (h : high < actual) : r < m.color := by
    have hf := W.rhi
    have hr := W.rsmall
    have he := X.color
    have eq := stable r hr
    by_cases q : m.color < r
    · have hhh := ord m.color r q hr
      omega
    · by_cases eq' : m.color = r
      · rw [eq'] at he
        omega
      · omega
  have ub (c : Nat) (hc : c ∈ m.color::used) : c < (moveState s u m).colors := by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact X.colorBound
    · exact Nat.lt_of_lt_of_le (W.usedBounds c hc) X.colorsLe
  have bsm : moveBound b m < 7 := by
    unfold moveBound
    split
    · assumption
    · exact W.bsmall
  have rsm : moveBound r m < 7 := by
    unfold moveBound
    split
    · assumption
    · exact W.rsmall
  cases back <;> simp only [Bool.false_eq_true, if_false, if_true, if_pos rfl] at hlt ⊢
  · change high < actual at hlt
    refine ⟨?_,⟨Nat.le_trans W.baseColors X.colorsLe,ord,W.bsmall,rsm,?_,?_,by have hh := W.orderedWindow; omega,ub,?_⟩⟩
    · by_cases hc : m.color < 7
      · simp [eligible,timeOK,unused,Nat.not_le.mpr hc,more hc hlt]
      · simp [eligible,timeOK,unused,Nat.le_of_not_gt hc]
    · rw [stable _ W.bsmall]
      exact W.blo
    · unfold moveBound
      split
      · exact Nat.le_of_eq X.color
      · rw [stable _ W.rsmall]
        exact Nat.le_trans W.rhi (Nat.le_of_lt hlt)
    · intro c hm
      rcases List.mem_cons.mp hm with rfl | hm
      · rw [X.color]
        have hh := W.orderedWindow
        omega
      · rw [X.keepsC _ (W.usedBounds _ hm)]
        have hh := W.usedBetween _ hm
        omega
  · change actual < low at hlt
    refine ⟨?_,⟨Nat.le_trans W.baseColors X.colorsLe,ord,bsm,W.rsmall,?_,?_,by have hh := W.orderedWindow; omega,ub,?_⟩⟩
    · by_cases hc : m.color < 7
      · simp [eligible,timeOK,unused,Nat.not_le.mpr hc,less hc hlt]
      · simp [eligible,timeOK,unused,Nat.le_of_not_gt hc]
    · unfold moveBound
      split
      · exact Nat.le_of_eq X.color.symm
      · rw [stable _ W.bsmall]
        exact Nat.le_trans (Nat.le_of_lt hlt) W.blo
    · rw [stable _ W.rsmall]
      exact W.rhi
    · intro c hm
      rcases List.mem_cons.mp hm with rfl | hm
      · rw [X.color]
        have hh := W.orderedWindow
        omega
      · rw [X.keepsC _ (W.usedBounds _ hm)]
        have hh := W.usedBetween _ hm
        omega

/-- Any interleaving with the right number of slots per arm covers the same
true ordered opposite walk. The priority chosen for a certificate is irrelevant. -/
theorem finish_covers {n : Nat} {G : Graph (Vertex n)} {root : Vertex n}
    (hp : G.Proper) (H : ¬ G.HasSix)
    (cube : ∀ {x y}, G.adj x y = true → CubeAdjacent x y)
    (plan : List Bool) {s : State} {axes : List (Fin n)} {f : Nat → Nat}
    (R : Realization G root s axes f) {x y b r low high : Nat} {used : List Nat}
    (W : Window s f b r low high used) (xb : x < 2 ^ s.axes) (yb : y < 2 ^ s.axes)
    (A B : List (Vertex n))
    (hA : G.Arm true low (decode root axes x) A)
    (hB : G.Arm false high (decode root axes y) B)
    (ca : plan.count true = A.length)
    (cb : plan.count false = B.length) :
    finish plan s x b y r used = true := by
  induction plan generalizing s axes f x y b r low high used A B with
  | nil => rfl
  | cons dir plan ih =>
    cases dir
    · cases B with
      | nil => simp at cb
      | cons v B =>
        obtain ⟨edge,ht,arm⟩ := hB
        obtain ⟨m,ys,f',X⟩ := normalized_step R hp H cube yb edge
        obtain ⟨ok,W'⟩ := window_step R W X false ht
        have oldX : x < 2 ^ (moveState s y m).axes :=
          Nat.lt_of_lt_of_le xb (Nat.pow_le_pow_right (by decide) X.axesLe)
        change step false s y r used _ = true
        apply List.any_eq_true.mpr
        refine ⟨m,X.move_mem false r used ok, ?_⟩
        simp only [Bool.and_eq_true, X.feasible, true_and]
        apply ih X.real W' oldX X.axisBound A B
        · rw [X.keepsV _ xb]
          exact hA
        · rw [X.endpoint]
          exact arm
        · simpa using ca
        · simpa using cb
    · cases A with
      | nil => simp at ca
      | cons v A =>
        obtain ⟨edge,ht,arm⟩ := hA
        obtain ⟨m,ys,f',X⟩ := normalized_step R hp H cube xb edge
        obtain ⟨ok,W'⟩ := window_step R W X true ht
        have oldY : y < 2 ^ (moveState s x m).axes :=
          Nat.lt_of_lt_of_le yb (Nat.pow_le_pow_right (by decide) X.axesLe)
        change step true s x b used _ = true
        apply List.any_eq_true.mpr
        refine ⟨m,X.move_mem true b used ok, ?_⟩
        simp only [Bool.and_eq_true, X.feasible, true_and]
        apply ih X.real W' X.axisBound oldY A B
        · rw [X.endpoint]
          exact arm
        · rw [X.keepsV _ yb]
          exact hB
        · simpa using ca
        · simpa using cb

theorem initial_window (s : State) (f : Nat → Nat) (i : Nat)
    (base : 7 ≤ s.colors) (small : i < 7)
    (order : ∀ j k, j < k → k < 7 → f j < f k) :
    Window s f i i (f i) (f i) [i] where
  baseColors := base
  order := order
  bsmall := small
  rsmall := small
  blo := Nat.le_refl _
  rhi := Nat.le_refl _
  orderedWindow := Nat.le_refl _
  usedBounds := by
    intro c hc
    have eq : c = i := by simpa using hc
    omega
  usedBetween := by
    intro c hc
    have eq : c = i := by simpa using hc
    subst c
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩

end RainbowSix.Cert
