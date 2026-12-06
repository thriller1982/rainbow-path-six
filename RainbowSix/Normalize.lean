import RainbowSix.Bridge

namespace RainbowSix

def axisIndex {n : Nat} (axes : List (Fin n)) (a : Fin n) : Nat :=
  axes.findIdx (· == a)

theorem axisIndex_lt_iff {n : Nat} (axes : List (Fin n)) (a : Fin n) :
    axisIndex axes a < axes.length ↔ a ∈ axes := by
  constructor
  · intro h
    obtain ⟨i,hi,hb⟩ := List.findIdx_lt_length.mp h
    have e : i = a := by simpa using hb
    simpa [e] using hi
  · intro h
    exact List.findIdx_lt_length.mpr ⟨a,h,by simp⟩

theorem axisIndex_of_absent {n : Nat} (axes : List (Fin n)) (a : Fin n)
    (h : a ∉ axes) : axisIndex axes a = axes.length := by
  apply List.findIdx_eq_length.mpr
  intro i hi
  have ne : i ≠ a := fun e => h (e ▸ hi)
  simp [ne]

theorem getElem_axisIndex {n : Nat} {axes : List (Fin n)} {a : Fin n}
    (hi : axisIndex axes a < axes.length) : axes[axisIndex axes a] = a := by
  have hp := @List.findIdx_getElem _ (· == a) axes hi
  simpa using hp

theorem axisIndex_getElem {n : Nat} {axes : List (Fin n)} (nd : axes.Nodup)
    {i : Nat} (hi : i < axes.length) : axisIndex axes axes[i] = i := by
  induction axes generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero => simp [axisIndex,List.findIdx_cons]
    | succ i =>
      have hin : i < xs.length := by simpa using hi
      have ne : a ≠ xs[i] := fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ List.getElem_mem hin)
      have beq : (a == xs[i]) = false := by simp [ne]
      simp only [axisIndex,List.getElem_cons_succ,List.findIdx_cons,beq,Bool.cond_false]
      change axisIndex xs xs[i] + 1 = i + 1
      rw [ih (List.nodup_cons.mp nd).2 hin]

theorem axisIndex_append_old {n : Nat} {axes more : List (Fin n)} {a : Fin n} (ha : a ∈ axes) :
    axisIndex (axes ++ more) a = axisIndex axes a := by
  have hl := (axisIndex_lt_iff axes a).mpr ha
  unfold axisIndex at *
  rw [List.findIdx_append,if_pos hl]

theorem axisIndex_append_new {n : Nat} {axes : List (Fin n)} {a : Fin n} (ha : a ∉ axes) :
    axisIndex (axes ++ [a]) a = axes.length := by
  have e := axisIndex_of_absent axes a ha
  unfold axisIndex at *
  rw [List.findIdx_append,e,if_neg (Nat.lt_irrefl _)]
  simp [List.findIdx_cons]

/-- Boolean cube position relative to the designated origin and numbered axes. -/
def decode {n : Nat} (root : Vertex n) (axes : List (Fin n)) (mask : Nat) : Vertex n :=
  fun i => Bool.xor (root i)
    (if i ∈ axes then mask.testBit (axisIndex axes i) else false)

@[simp] theorem decode_zero {n : Nat} (root : Vertex n) (axes : List (Fin n)) :
    decode root axes 0 = root := by
  funext i
  simp [decode]

theorem decode_injective_below {n : Nat} (root : Vertex n) {axes : List (Fin n)}
    (nd : axes.Nodup) {x y : Nat} (hx : x < 2^axes.length) (hy : y < 2^axes.length)
    (eq : decode root axes x = decode root axes y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < axes.length
  · have hh := congrFun eq axes[i]
    have hm : axes[i] ∈ axes := List.getElem_mem hi
    simp only [decode,if_pos hm,axisIndex_getElem nd hi] at hh
    cases hb : root axes[i] <;> simp [hb] at hh <;> exact hh
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))]

theorem decode_on_axis {n : Nat} (root : Vertex n) {axes : List (Fin n)}
    (nd : axes.Nodup) (mask : Nat) {i : Nat} (hi : i < axes.length) :
    decode root axes (mask ^^^ (1 <<< i)) = flip axes[i] (decode root axes mask) := by
  funext j
  simp only [decode,flip,Nat.testBit_xor,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
  by_cases hj : j = axes[i]
  · subst j
    have hm : axes[i] ∈ axes := List.getElem_mem hi
    simp only [if_pos hm,if_pos rfl,axisIndex_getElem nd hi,decide_True]
    cases root axes[i] <;> cases mask.testBit i <;> decide
  · simp only [if_neg hj]
    by_cases hm : j ∈ axes
    · have hlt : axisIndex axes j < axes.length := (axisIndex_lt_iff axes j).mpr hm
      have hne : i ≠ axisIndex axes j := by
        intro e
        have h := getElem_axisIndex hlt
        subst i
        exact hj h.symm
      simp [hm,hne]
    · simp [hm]

theorem decode_append_axis {n : Nat} (root : Vertex n) (axes : List (Fin n))
    (a : Fin n) {mask : Nat} (hm : mask < 2^axes.length) :
    decode root (axes ++ [a]) mask = decode root axes mask := by
  funext j
  by_cases hj : j ∈ axes
  · have hmore : j ∈ axes ++ [a] := List.mem_append.mpr (Or.inl hj)
    simp [decode,hj,hmore,axisIndex_append_old hj]
  · by_cases eq : j = a
    · subst j
      have hmore : a ∈ axes ++ [a] := List.mem_append.mpr (Or.inr (by simp))
      simp [decode,hj,hmore,axisIndex_append_new hj,Nat.testBit_lt_two_pow hm]
    · have hmore : j ∉ axes ++ [a] := by simp [hj,eq]
      simp [decode,hj,hmore]

theorem onAxis_lt_pow {mask i k : Nat} (hm : mask < 2^k) (hi : i < k) :
    mask ^^^ (1 <<< i) < 2^k := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  have le : 2^k ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
  have ne : i ≠ j := by omega
  simp [Nat.shiftLeft_eq,Nat.testBit_two_pow,ne,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm le)]

theorem axes_append_nodup {n : Nat} {axes : List (Fin n)} (nd : axes.Nodup) {a : Fin n}
    (fresh : a ∉ axes) : (axes ++ [a]).Nodup := by
  change (axes ++ [a]).Pairwise (· ≠ ·)
  rw [List.pairwise_append]
  refine ⟨nd,by simp,?_⟩
  intro i hi j hj eq
  have jo : j = a := by simpa using hj
  exact fresh ((eq.trans jo) ▸ hi)

theorem decode_on_fresh_axis {n : Nat} (root : Vertex n) {axes : List (Fin n)}
    (nd : axes.Nodup) {a : Fin n} (fresh : a ∉ axes) {mask : Nat}
    (hm : mask < 2^axes.length) :
    decode root (axes ++ [a]) (mask ^^^ (1 <<< axes.length)) = flip a (decode root axes mask) := by
  have hi : axes.length < (axes ++ [a]).length := by simp
  rw [decode_on_axis root (axes_append_nodup nd fresh) mask hi,
      decode_append_axis root axes a hm]
  simp

structure NormalizedSeven {n : Nat} (a b c d u w z : Vertex n)
    (axes : List (Fin n)) (mask : Nat) : Prop where
  nodup : axes.Nodup
  mask_cases : mask ∈ [5,6,12,20]
  axis_count : axes.length = if mask = 20 then 5 else 4
  decode_a : decode a axes 0 = a
  decode_b : decode a axes 1 = b
  decode_c : decode a axes 3 = c
  decode_d : decode a axes 2 = d
  decode_u : decode a axes 4 = u
  decode_w : decode a axes mask = w
  decode_z : decode a axes 8 = z

private theorem eq_if_same_axis {n : Nat} {a b c : Vertex n} {i j : Fin n}
    (hb : b = flip i a) (hc : c = flip j a) (h : i = j) : b = c := by rw [hb,hc,h]

private theorem cubeAdj_symm {n : Nat} {a b : Vertex n} (h : CubeAdjacent a b) :
    CubeAdjacent b a := by
  obtain ⟨i,hi,rest⟩ := h
  exact ⟨i,Ne.symm hi,fun j hj => (rest j hj).symm⟩

/-- Number the four base axes by square-then-tail order, and append the
only possible additional axis when the longer tail uses a fresh direction. -/
theorem normalize_seven_cube {n : Nat} {a b c d u w z : Vertex n}
    (nd : [a,b,c,d,u,w,z].Nodup)
    (ab : CubeAdjacent a b) (bc : CubeAdjacent b c) (cd : CubeAdjacent c d)
    (da : CubeAdjacent d a) (au : CubeAdjacent a u) (uw : CubeAdjacent u w)
    (az : CubeAdjacent a z) : ∃ axes mask, NormalizedSeven a b c d u w z axes mask := by
  obtain ⟨x,hb⟩ := flip_of_cubeAdjacent ab
  obtain ⟨y,hd⟩ := flip_of_cubeAdjacent (cubeAdj_symm da)
  obtain ⟨i,hu⟩ := flip_of_cubeAdjacent au
  obtain ⟨k,hz⟩ := flip_of_cubeAdjacent az
  obtain ⟨j,hc⟩ := flip_of_cubeAdjacent bc
  obtain ⟨l,hl⟩ := flip_of_cubeAdjacent cd
  obtain ⟨t,hw⟩ := flip_of_cubeAdjacent uw
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have neAC : a ≠ c := nd.1.2.1
  have neAW : a ≠ w := nd.1.2.2.2.2.1
  have neBD : b ≠ d := nd.2.1.2.1
  have neBU : b ≠ u := nd.2.1.2.2.1
  have neBZ : b ≠ z := nd.2.1.2.2.2.2
  have neDU : d ≠ u := nd.2.2.2.1.1
  have neDZ : d ≠ z := nd.2.2.2.1.2.2
  have neUZ : u ≠ z := nd.2.2.2.2.1.2
  have xj : x ≠ j := by
    intro he
    subst j
    rw [hb,flip_twice] at hc
    exact neAC hc.symm
  have jl : j ≠ l := by
    intro he
    subst l
    rw [hc,flip_twice] at hl
    exact neBD hl.symm
  have closed : travel a [x,j,l,y] = a := by
    change flip y (flip l (flip j (flip x a))) = a
    rw [← hb,← hc,← hl,hd,flip_twice]
  have jy := (square_opposites xj jl closed).2
  rw [jy] at hc
  have hw_not_i : t ≠ i := by
    intro eq
    rw [eq,hu,flip_twice] at hw
    exact neAW hw.symm
  have xneY : x ≠ y := fun h => neBD (eq_if_same_axis hb hd h)
  have xneI : x ≠ i := fun h => neBU (eq_if_same_axis hb hu h)
  have xneK : x ≠ k := fun h => neBZ (eq_if_same_axis hb hz h)
  have yneI : y ≠ i := fun h => neDU (eq_if_same_axis hd hu h)
  have yneK : y ≠ k := fun h => neDZ (eq_if_same_axis hd hz h)
  have ineK : i ≠ k := fun h => neUZ (eq_if_same_axis hu hz h)
  let axes := [x,y,i,k]
  have daxis : axes.Nodup := by
    simp [axes,xneY,xneI,xneK,yneI,yneK,ineK]
  have D0 : decode a axes 0 = a := decode_zero a axes
  have D1 : decode a axes 1 = b := by
    have e := decode_on_axis a daxis 0 (i := 0) (by simp [axes])
    rw [show (0 ^^^ (1 <<< 0) : Nat) = 1 by decide,D0] at e
    simpa [axes,hb] using e
  have D2 : decode a axes 2 = d := by
    have e := decode_on_axis a daxis 0 (i := 1) (by simp [axes])
    rw [show (0 ^^^ (1 <<< 1) : Nat) = 2 by decide,D0] at e
    simpa [axes,hd] using e
  have D3 : decode a axes 3 = c := by
    have e := decode_on_axis a daxis 1 (i := 1) (by simp [axes])
    rw [show (1 ^^^ (1 <<< 1) : Nat) = 3 by decide,D1] at e
    simpa [axes,hc] using e
  have D4 : decode a axes 4 = u := by
    have e := decode_on_axis a daxis 0 (i := 2) (by simp [axes])
    rw [show (0 ^^^ (1 <<< 2) : Nat) = 4 by decide,D0] at e
    simpa [axes,hu] using e
  have D8 : decode a axes 8 = z := by
    have e := decode_on_axis a daxis 0 (i := 3) (by simp [axes])
    rw [show (0 ^^^ (1 <<< 3) : Nat) = 8 by decide,D0] at e
    simpa [axes,hz] using e
  by_cases tx : t = x
  · have D5 : decode a axes 5 = w := by
      have e := decode_on_axis a daxis 4 (i := 0) (by simp [axes])
      rw [show (4 ^^^ (1 <<< 0) : Nat) = 5 by decide,D4] at e
      simpa [axes,hw,tx] using e
    exact ⟨axes,5,⟨daxis,by decide,by rfl,D0,D1,D3,D2,D4,D5,D8⟩⟩
  by_cases ty : t = y
  · have D6 : decode a axes 6 = w := by
      have e := decode_on_axis a daxis 4 (i := 1) (by simp [axes])
      rw [show (4 ^^^ (1 <<< 1) : Nat) = 6 by decide,D4] at e
      simpa [axes,hw,ty] using e
    exact ⟨axes,6,⟨daxis,by decide,by rfl,D0,D1,D3,D2,D4,D6,D8⟩⟩
  by_cases tk : t = k
  · have D12 : decode a axes 12 = w := by
      have e := decode_on_axis a daxis 4 (i := 3) (by simp [axes])
      rw [show (4 ^^^ (1 <<< 3) : Nat) = 12 by decide,D4] at e
      simpa [axes,hw,tk] using e
    exact ⟨axes,12,⟨daxis,by decide,by rfl,D0,D1,D3,D2,D4,D12,D8⟩⟩
  have fresh : t ∉ axes := by simp [axes,tx,ty,tk,hw_not_i]
  have extend {m : Nat} (hm : m < 16) : decode a (axes ++ [t]) m = decode a axes m :=
    decode_append_axis a axes t (by simpa [axes] using hm)
  have D20 : decode a (axes ++ [t]) 20 = w := by
    have e := decode_on_fresh_axis a daxis fresh (mask := 4) (by simp [axes])
    rw [show (4 ^^^ (1 <<< axes.length) : Nat) = 20 by change (4 ^^^ (1 <<< 4) : Nat) = 20; decide,D4] at e
    simpa [hw] using e
  exact ⟨axes ++ [t],20,⟨axes_append_nodup daxis fresh,by decide,by rfl,
    (extend (by decide)).trans D0,(extend (by decide)).trans D1,
    (extend (by decide)).trans D3,(extend (by decide)).trans D2,
    (extend (by decide)).trans D4,D20,(extend (by decide)).trans D8⟩⟩

end RainbowSix
