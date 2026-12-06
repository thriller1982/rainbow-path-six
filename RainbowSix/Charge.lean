import RainbowSix.Ledger

namespace RainbowSix
namespace Swap

variable {V : Type} [DecidableEq V]

theorem colorsOf_strict (S : List (Swap V)) (x : V)
    (hs : S.Pairwise Before) : (colorsOf S x).Pairwise (· < ·) := by
  have monotone : (colorsOf S x).Pairwise (· ≤ ·) := by
    induction S generalizing x with
    | nil => simp [colorsOf,itinerary]
    | cons e S ih =>
      have h := List.pairwise_cons.mp hs
      by_cases eq : x = e.next x
      · simpa only [colorsOf,itinerary,if_pos eq] using ih (e.next x) h.2
      · simp only [colorsOf,itinerary,if_neg eq,List.map_cons,List.pairwise_cons]
        refine ⟨?_,ih (e.next x) h.2⟩
        intro c hc
        obtain ⟨f,hf,rfl⟩ := color_in_schedule hc
        exact (h.1 f hf).1
  exact (monotone.and (colorsOf_nodup S x hs)).imp (fun h => by omega)

/-- A time-stamped departure of one chip. Stationary exchanges are omitted. -/
def markEvents : List (Swap V) → Nat → V → List (Nat × V)
  | [], _, _ => []
  | e :: S, i, x =>
    let y := e.next x
    if x = y then markEvents S (i+1) y else (i,x) :: markEvents S (i+1) y

theorem markEvents_length (S : List (Swap V)) (i : Nat) (x : V) :
    (markEvents S i x).length = (itinerary S x).length := by
  induction S generalizing x i with
  | nil => rfl
  | cons e S ih =>
    by_cases h : x = e.next x
    · simpa only [markEvents,itinerary,if_pos h] using ih (i+1) (e.next x)
    · simpa only [markEvents,itinerary,if_neg h,List.length_cons] using
        congrArg Nat.succ (ih (i+1) (e.next x))

private theorem time_ge {S : List (Swap V)} {i : Nat} {x : V} {q : Nat × V}
    (h : q ∈ markEvents S i x) : i ≤ q.1 := by
  induction S generalizing i x with
  | nil => simp [markEvents] at h
  | cons e S ih =>
    by_cases he : x = e.next x
    · simp only [markEvents,if_pos he] at h
      have hh := ih h
      omega
    · simp only [markEvents,if_neg he,List.mem_cons] at h
      rcases h with hh | hh
      · subst q
        exact Nat.le_refl _
      · have hk := ih hh
        omega

theorem markEvents_nodup (S : List (Swap V)) (i : Nat) (x : V) :
    (markEvents S i x).Nodup := by
  induction S generalizing i x with
  | nil => simp [markEvents]
  | cons e S ih =>
    by_cases he : x = e.next x
    · simpa only [markEvents,if_pos he] using ih (i+1) (e.next x)
    · simp only [markEvents,if_neg he,List.nodup_cons]
      refine ⟨fun h => ?_, ih (i+1) (e.next x)⟩
      have ht := time_ge h
      change i+1 ≤ i at ht
      omega

/-- A marked move belongs to a unique chip, even without color restrictions. -/
theorem markEvents_owner {S : List (Swap V)} {i : Nat} {x y : V} {q : Nat × V}
    (hx : q ∈ markEvents S i x) (hy : q ∈ markEvents S i y) : x = y := by
  induction S generalizing i x y with
  | nil => simp [markEvents] at hx
  | cons e S ih =>
    have classify (a : V) (h : q ∈ markEvents (e :: S) i a) :
        q = (i,a) ∨ q ∈ markEvents S (i+1) (e.next a) := by
      by_cases he : a = e.next a
      · exact Or.inr (by simpa only [markEvents,if_pos he] using h)
      · simpa only [markEvents,if_neg he,List.mem_cons] using h
    rcases classify x hx with h₁ | h₁ <;> rcases classify y hy with h₂ | h₂
    · exact congrArg Prod.snd (h₁.symm.trans h₂)
    · have h := time_ge h₂
      rw [h₁] at h
      simp at h
      omega
    · have h := time_ge h₁
      rw [h₂] at h
      simp at h
      omega
    · exact e.next_injective (ih h₁ h₂)

theorem markEvents_append (S T : List (Swap V)) (i : Nat) (x : V) :
    markEvents (S ++ T) i x = markEvents S i x ++
      markEvents T (i+S.length) (position S x) := by
  induction S generalizing x i with
  | nil => simp [markEvents,position]
  | cons e S ih =>
    have shift : i+1+S.length = i+(e::S).length := by simp; omega
    have h' := ih (i+1) (e.next x)
    rw [shift] at h'
    simp only [List.cons_append, markEvents, position]
    split
    · exact h'
    · exact congrArg (List.cons (i,x)) h'

theorem markEvents_at_exchange (P T : List (Swap V)) (e : Swap V) (i : Nat) (x : V)
    (h : e.next (position P x) ≠ position P x) :
    (markEvents (P ++ e :: T) i x)[(itinerary P x).length]? = some (i+P.length,position P x) := by
  rw [← markEvents_length P i x, markEvents_append, List.getElem?_append_right (Nat.le_refl _)]
  simp [markEvents,Ne.symm h]

theorem itinerary_at_exchange_index (P T : List (Swap V)) (e : Swap V) (x : V)
    (h : e.next (position P x) ≠ position P x) :
    (itinerary (P ++ e :: T) x)[(itinerary P x).length]? =
      some ⟨position P x,e.next (position P x),e.color⟩ := by
  rw [itinerary_at_swap P T e x h, List.getElem?_append_right (Nat.le_refl _)]
  simp

/-- An indexed move recovers the actual exchange and the chip's occupied
endpoint at that time, even when there were stationary earlier exchanges. -/
theorem markEvents_get_decomp {S : List (Swap V)} {i : Nat} {x : V} {j : Nat} {q : Nat × V}
    (h : (markEvents S i x)[j]? = some q) :
    ∃ (P T : List (Swap V)) (e : Swap V), S = P ++ e :: T ∧
      j = (itinerary P x).length ∧ q = (i+P.length,position P x) ∧
      e.next (position P x) ≠ position P x := by
  induction S generalizing i j x with
  | nil => simp [markEvents] at h
  | cons e S ih =>
    by_cases stay : x = e.next x
    · simp only [markEvents,if_pos stay] at h
      obtain ⟨P,T,f,hS,hj,hq,hn⟩ := ih h
      refine ⟨e::P,T,f,by simp [hS],?_,?_,hn⟩
      · simpa only [itinerary,if_pos stay] using hj
      · have eq : i+1+P.length = i+(e::P).length := by simp; omega
        simpa only [eq,position] using hq
    · cases j with
      | zero =>
        simp only [markEvents,if_neg stay,List.getElem?_cons_zero,Option.some.injEq] at h
        exact ⟨[],S,e,rfl,rfl,by simpa only [List.length_nil,Nat.add_zero,position] using h.symm,Ne.symm stay⟩
      | succ j =>
        simp only [markEvents,if_neg stay,List.getElem?_cons_succ] at h
        obtain ⟨P,T,f,hS,hj,hq,hn⟩ := ih h
        refine ⟨e::P,T,f,by simp [hS],?_,?_,hn⟩
        · simpa only [itinerary,if_neg stay,List.length_cons] using congrArg Nat.succ hj
        · have eq : i+1+P.length = i+(e::P).length := by simp; omega
          simpa only [eq,position] using hq

/-- The order flag is true for the seven-step trace starting at its long-tail tip. -/
def firstMarked (startsLong : Bool) : Nat := if startsLong then 3 else 2

def selectedEvents (S : List (Swap V)) (i : Nat) (startsLong : Bool) (x : V) : List (Nat × V) :=
  if (itinerary S x).length = 7 then ((markEvents S i x).drop (firstMarked startsLong)).take 2 else []

theorem selectedEvents_sublist (S : List (Swap V)) (i : Nat) (b : Bool) (x : V) :
    (selectedEvents S i b x).Sublist (markEvents S i x) := by
  unfold selectedEvents
  split
  · exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
  · exact List.nil_sublist _

theorem selectedEvents_length (S : List (Swap V)) (i : Nat) (b : Bool) (x : V) :
    (selectedEvents S i b x).length = if (itinerary S x).length = 7 then 2 else 0 := by
  by_cases h : (itinerary S x).length = 7
  · have hl := (markEvents_length S i x).trans h
    cases b <;> simp [selectedEvents,h,firstMarked,hl] <;> decide
  · simp [selectedEvents,h]

/-- At each exchange, mark exactly those departures selected in a complete
seven-step itinerary. The old-vertex label uniquely identifies its chip. -/
def chargeRule (L : List V) (S : List (Swap V)) (i : Nat) (orient : V → Bool) : ChargeRule V :=
  fun time x => L.any (fun start => decide ((time,x) ∈ selectedEvents S i (orient start) start))


theorem vertex_prefix_at_position (S : List (Swap V)) (x : V) :
    ∃ A : List V, A.length = (itinerary S x).length ∧
      verticesOf S x = A ++ [position S x] := by
  induction S generalizing x with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons e S ih =>
    obtain ⟨A,hA,hv⟩ := ih (e.next x)
    by_cases h : x = e.next x
    · refine ⟨A, ?_, ?_⟩
      · simpa only [itinerary, if_pos h] using hA
      · simpa only [verticesOf,itinerary,if_pos h,← h,position] using hv
    · refine ⟨x::A, ?_, ?_⟩
      · simpa only [itinerary,if_neg h,List.length_cons] using congrArg Nat.succ hA
      · have hv' := congrArg (List.cons x) hv
        simpa only [verticesOf,itinerary,if_neg h,List.map_cons,List.cons_append,position] using hv'

/-- The two vertices of an exchange appear at its index as a chip movement. -/
theorem verticesOf_exchange_decomp (P T : List (Swap V)) (e : Swap V) (x : V)
    (h : e.next (position P x) ≠ position P x) :
    ∃ A B : List V, A.length = (itinerary P x).length ∧
      verticesOf (P ++ e :: T) x = A ++ position P x :: e.next (position P x) :: B := by
  obtain ⟨A,hA,hv⟩ := vertex_prefix_at_position P x
  let B := (itinerary T (e.next (position P x))).map Move.finish
  refine ⟨A,B,hA,?_⟩
  unfold verticesOf
  rw [itinerary_at_swap P T e x h, List.map_append,List.map_cons]
  change verticesOf P x ++ e.next (position P x) :: B = _
  rw [hv, List.append_assoc]
  rfl

theorem chargeRule_true {L : List V} {S : List (Swap V)} {i t : Nat} {orient : V → Bool} {v : V} :
    chargeRule L S i orient t v = true ↔ ∃ x ∈ L, (t,v) ∈ selectedEvents S i (orient x) x := by
  simp [chargeRule,List.any_eq_true]

theorem chargeRule_at_owner {L : List V} {S : List (Swap V)} {i t : Nat} {orient : V → Bool} {v x : V}
    (hx : x ∈ L) (event : (t,v) ∈ markEvents S i x) :
    chargeRule L S i orient t v = true ↔ (t,v) ∈ selectedEvents S i (orient x) x := by
  rw [chargeRule_true]
  constructor
  · rintro ⟨s,_,hs⟩
    have eq := markEvents_owner
      ((selectedEvents_sublist S i (orient s) s).subset hs) event
    simpa [eq] using hs
  · exact fun he => ⟨x,hx,he⟩

private theorem sendsMove_of_splits (R : ChargeRule V) (S : List (Swap V)) (i : Nat)
    (h : ∀ (P T : List (Swap V)) (e : Swap V) (v : V), S = P ++ e :: T →
      R (i+P.length) v = true → e.next v ≠ v) : sendsMove R S i := by
  induction S generalizing i with
  | nil => trivial
  | cons e S ih =>
    refine ⟨fun v hv => h [] S e v rfl (by simpa using hv),ih (i+1) ?_⟩
    intro P T f v hS hv
    apply h (e::P) T f v (by simp [hS])
    have eq : i+(e::P).length = i+1+P.length := by simp; omega
    simpa only [eq] using hv

private theorem prefix_eq_of_lengths {T : Type} {A B C D : List T}
    (h : A ++ B = C ++ D) (hl : A.length = C.length) : A = C := by
  have hh := congrArg (List.take A.length) h
  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)] at hh
  rw [hl, List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)] at hh
  exact hh

/-- Charging can only occur at a real, nonstationary oriented exchange. -/
theorem chargeRule_sendsMove (L : List V) (S : List (Swap V)) (i : Nat) (orient : V → Bool) :
    sendsMove (chargeRule L S i orient) S i := by
  apply sendsMove_of_splits
  intro P T e v eq hv
  obtain ⟨x,_,he⟩ := chargeRule_true.mp hv
  have hm := (selectedEvents_sublist S i (orient x) x).subset he
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨P',T',e',eq',_,tag,moved⟩ := markEvents_get_decomp hj
  have stamp := congrArg Prod.fst tag
  have before := congrArg Prod.snd tag
  change i+P.length = i+P'.length at stamp
  change v = position P' x at before
  have same := prefix_eq_of_lengths (eq.symm.trans eq') (by omega)
  subst P'
  have tail : e :: T = e' :: T' := (List.append_right_inj P).mp (eq.symm.trans eq')
  have se := (List.cons.inj tail).1
  subst e'
  simpa only [before] using moved

private theorem outgoing_eq_markEvents (R : ChargeRule V) (S : List (Swap V)) (i : Nat) (x : V)
    (h : sendsMove R S i) :
    outgoing R S i x = ((markEvents S i x).map (fun q => unitCharge (R q.1 q.2))).sum := by
  induction S generalizing i x with
  | nil => rfl
  | cons e S ih =>
    have ht := ih (i+1) (e.next x) h.2
    by_cases he : x = e.next x
    · have hnot : R i x = false := by
        cases hh : R i x
        · rfl
        · exact ((h.1 _ hh) he.symm).elim
      simpa only [outgoing,markEvents,if_pos he,hnot,unitCharge,Bool.false_eq_true,
        if_false,Nat.zero_add] using ht
    · simp only [outgoing,markEvents,if_neg he,List.map_cons,List.sum_cons,ht]

private theorem filter_selected {A : Type} {X Y : List A} (p : A → Bool)
    (nd : X.Nodup) (hs : Y.Sublist X) (hp : ∀ x ∈ X, p x = true ↔ x ∈ Y) :
    X.filter p = Y := by
  induction hs with
  | slnil => rfl
  | @cons l r a hs ih =>
    have h := List.nodup_cons.mp nd
    have hn : a ∉ l := fun hy => h.1 (hs.subset hy)
    have hfalse : ¬ p a := fun he => hn ((hp a (by simp)).mp he)
    rw [List.filter_cons_of_neg hfalse]
    exact ih h.2 (fun x hx => hp x (List.mem_cons_of_mem _ hx))
  | @cons₂ l r a hs ih =>
    have h := List.nodup_cons.mp nd
    have htrue : p a := (hp a (by simp)).mpr (by simp)
    rw [List.filter_cons_of_pos htrue, ih h.2]
    intro x hx
    have ne : x ≠ a := fun e => h.1 (e ▸ hx)
    simpa [ne] using hp x (List.mem_cons_of_mem _ hx)


private theorem unit_sum_filter {A : Type} (p : A → Bool) (X : List A) :
    (X.map (fun x => unitCharge (p x))).sum = (X.filter p).length := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    cases h : p x <;> simp [unitCharge] <;> omega

/-- Every length-seven chip sends exactly two units, and no other chip sends. -/
theorem chargeRule_outgoing (L : List V) (S : List (Swap V)) (i : Nat) (orient : V → Bool)
    {x : V} (hx : x ∈ L) :
    outgoing (chargeRule L S i orient) S i x = if (itinerary S x).length = 7 then 2 else 0 := by
  let R := chargeRule L S i orient
  let X := markEvents S i x
  let Y := selectedEvents S i (orient x) x
  rw [outgoing_eq_markEvents _ _ _ _ (chargeRule_sendsMove L S i orient), unit_sum_filter]
  change (X.filter (fun q => R q.1 q.2)).length = _
  have f : X.filter (fun q => R q.1 q.2) = X.filter (fun q => decide (q ∈ Y)) := by
    apply List.filter_congr
    intro q hq
    obtain ⟨t,v⟩ := q
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact chargeRule_at_owner hx hq
  have zz : X.filter (fun q => decide (q ∈ Y)) = Y :=
    filter_selected (fun q => decide (q ∈ Y)) (markEvents_nodup S i x)
      (selectedEvents_sublist S i (orient x) x) (by intro; simp)
  rw [f,zz]
  exact selectedEvents_length S i (orient x) x


/-- The selected block determines the two exact move indices of the sender. -/
theorem selectedEvents_get_range {S : List (Swap V)} {i : Nat} {b : Bool} {x : V} {q : Nat × V}
    (h : q ∈ selectedEvents S i b x) :
    (itinerary S x).length = 7 ∧ ∃ j, (markEvents S i x)[j]? = some q ∧
      firstMarked b ≤ j ∧ j < firstMarked b + 2 := by
  by_cases len : (itinerary S x).length = 7
  · have hm : q ∈ ((markEvents S i x).drop (firstMarked b)).take 2 := by
      simpa only [selectedEvents,if_pos len] using h
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
    have jlt : j < 2 := by
      by_cases hj' : j < 2
      · exact hj'
      · rw [List.getElem?_take_eq_none (by omega)] at hj
        contradiction
    rw [List.getElem?_take_of_lt jlt, List.getElem?_drop] at hj
    exact ⟨len,firstMarked b+j,hj,by omega,by omega⟩
  · simp [selectedEvents,len] at h

theorem receiptMarks_true_decomp {R : ChargeRule V} {S : List (Swap V)} {i : Nat} {x : V} {j : Nat}
    (h : (receiptMarks R S i x)[j]? = some true) :
    ∃ (P T : List (Swap V)) (e : Swap V), S = P ++ e :: T ∧
      j = (itinerary P x).length ∧ e.next (position P x) ≠ position P x ∧
      R (i+P.length) (e.next (position P x)) = true := by
  induction S generalizing i j x with
  | nil => simp [receiptMarks] at h
  | cons e S ih =>
    by_cases stay : x = e.next x
    · simp only [receiptMarks,if_pos stay] at h
      obtain ⟨P,T,f,hS,hj,hn,hr⟩ := ih h
      refine ⟨e::P,T,f,by simp [hS],?_,hn,?_⟩
      · simpa only [itinerary,if_pos stay] using hj
      · have eq : i+1+P.length = i+(e::P).length := by simp; omega
        simpa only [eq,position] using hr
    · cases j with
      | zero =>
        simp only [receiptMarks,if_neg stay,List.getElem?_cons_zero,Option.some.injEq] at h
        exact ⟨[],S,e,rfl,rfl,Ne.symm stay,by simpa only [List.length_nil,Nat.add_zero,position] using h⟩
      | succ j =>
        simp only [receiptMarks,if_neg stay,List.getElem?_cons_succ] at h
        obtain ⟨P,T,f,hS,hj,hn,hr⟩ := ih h
        refine ⟨e::P,T,f,by simp [hS],?_,hn,?_⟩
        · simpa only [itinerary,if_neg stay,List.length_cons] using congrArg Nat.succ hj
        · have eq : i+1+P.length = i+(e::P).length := by simp; omega
          simpa only [eq,position] using hr

/-- Identify the original chip from which an opposite mark was received. -/
theorem chargeRule_opposite {L : List V} {S P T : List (Swap V)} {e : Swap V}
    {i : Nat} {orient : V → Bool} {x : V}
    (eq : S = P ++ e :: T) (h : chargeRule L S i orient (i+P.length) (e.next (position P x)) = true) :
    ∃ y ∈ L, position P y = e.next (position P x) ∧ e.next (position P y) = position P x ∧
      (i+P.length,position P y) ∈ selectedEvents S i (orient y) y := by
  obtain ⟨y,hy,he⟩ := chargeRule_true.mp h
  have hm := (selectedEvents_sublist S i (orient y) y).subset he
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨P',T',e',eq',_,tag,_⟩ := markEvents_get_decomp hj
  have stamp := congrArg Prod.fst tag
  have before := congrArg Prod.snd tag
  change i+P.length = i+P'.length at stamp
  change e.next (position P x) = position P' y at before
  have same := prefix_eq_of_lengths (eq.symm.trans eq') (by omega)
  subst P'
  refine ⟨y,hy,before.symm,?_,?_⟩
  · rw [← before,next_involutive]
  · simpa only [← before] using he

/-- A selected sender really moves at one of its two designated slots. -/
theorem selectedEvents_exchange_index {S P T : List (Swap V)} {e : Swap V}
    {i : Nat} {b : Bool} {x : V}
    (eq : S = P ++ e :: T) (move : e.next (position P x) ≠ position P x)
    (h : (i+P.length,position P x) ∈ selectedEvents S i b x) :
    (itinerary S x).length = 7 ∧ firstMarked b ≤ (itinerary P x).length ∧
      (itinerary P x).length < firstMarked b+2 := by
  obtain ⟨ln,j,hj,hlo,hhi⟩ := selectedEvents_get_range h
  have hq := markEvents_at_exchange P T e i x move
  rw [← eq] at hq
  have jl : j < (markEvents S i x).length := by
    by_cases hlt : j < (markEvents S i x).length
    · exact hlt
    · rw [List.getElem?_eq_none (by omega)] at hj
      contradiction
  have ive := List.getElem?_inj jl (markEvents_nodup S i x) (hj.trans hq.symm)
  rw [ive] at hlo hhi
  exact ⟨ln,hlo,hhi⟩

private theorem not_selected_at_initial {S : List (Swap V)} {i : Nat} {b : Bool} {x v : V} :
    (i,v) ∉ selectedEvents S i b x := by
  intro h
  cases S with
  | nil => simp [selectedEvents,itinerary] at h
  | cons e S =>
    have hn : (i,v) ∉ markEvents S (i+1) (e.next x) := by
      intro hm
      have hh := time_ge hm
      change i+1 ≤ i at hh
      omega
    by_cases still : x = e.next x
    · exact hn (by simpa only [markEvents,if_pos still] using
        (selectedEvents_sublist (e::S) i b x).subset h)
    · unfold selectedEvents at h
      split at h
      · have hm := List.mem_of_mem_take h
        simp only [markEvents,if_neg still] at hm
        cases b
        · change (i,v) ∈ (markEvents S (i+1) (e.next x)).drop 1 at hm
          exact hn (List.mem_of_mem_drop hm)
        · change (i,v) ∈ (markEvents S (i+1) (e.next x)).drop 2 at hm
          exact hn (List.mem_of_mem_drop hm)
      · simp at h

theorem chargeRule_first_silent (L : List V) (S : List (Swap V)) (i : Nat) (orient : V → Bool) (x : V) :
    chargeRule L S i orient i x = false := by
  cases h : chargeRule L S i orient i x
  · rfl
  · obtain ⟨v,_,hm⟩ := chargeRule_true.mp h
    exact (not_selected_at_initial hm).elim

/-- Exact opposite-event hypothesis separating the geometric C/D bounds
from the concrete charging and accounting proof. Here x receives from y. -/
def OppositeCapacity (L : List V) (S : List (Swap V)) (i : Nat) (orient : V → Bool) : Prop :=
  ∀ (P T : List (Swap V)) (e : Swap V) (x y : V),
    S = P ++ e :: T → x ∈ L → y ∈ L →
    position P y = e.next (position P x) → e.next (position P y) = position P x →
    e.next (position P x) ≠ position P x →
    (i+P.length, position P y) ∈ selectedEvents S i (orient y) y →
    (itinerary S x).length ≤ 5 ∧
      ((itinerary S x).length = 5 → (itinerary P x).length = 0 ∨ (itinerary P x).length = 4)

theorem received_move_bounds {L : List V} {S : List (Swap V)} {i : Nat} {orient : V → Bool}
    (loc : OppositeCapacity L S i orient) {x : V} (hx : x ∈ L) {j : Nat}
    (h : (receiptMarks (chargeRule L S i orient) S i x)[j]? = some true) :
    (itinerary S x).length ≤ 5 ∧ ((itinerary S x).length = 5 → j = 0 ∨ j = 4) := by
  obtain ⟨P,T,e,eq,hj,mv,r⟩ := receiptMarks_true_decomp h
  obtain ⟨y,hy,hpos,hopp,hsend⟩ := chargeRule_opposite eq r
  simpa only [hj] using loc P T e x y eq hx hy hpos hopp mv hsend

/-- The complete scheduling-accounting implication; only the indicated local
opposite-path exclusions, a length bound and the short-first construction are inputs. -/
theorem charge_bound (L : List V) (nd : L.Nodup) (S : List (Swap V)) (i : Nat)
    (orient : V → Bool)
    (hs : ∀ e ∈ S, e.left ∈ L ∧ e.right ∈ L ∧ e.left ≠ e.right)
    (bound : ∀ x ∈ L, (itinerary S x).length ≤ 7)
    (loc : OppositeCapacity L S i orient)
    (shortFirst : ∃ (e : Swap V) (T : List (Swap V)) (x : V),
      S = e :: T ∧ x ∈ L ∧ e.next x ≠ x ∧ (itinerary S x).length ≤ 4) :
    2*S.length < 6*L.length := by
  let R := chargeRule L S i orient
  apply concrete_discharge L nd R S i hs (chargeRule_sendsMove L S i orient) bound
    (fun _ hx => chargeRule_outgoing L S i orient hx)
  · intro x hx hlen hm
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
    have hh := (received_move_bounds loc hx hj).1
    omega
  · intro x hx hlen
    have middle (j : Nat) (hlo : 1 ≤ j) (hhi : j ≤ 3) : (receiptMarks R S i x)[j]? = some false := by
      have ml := (receiptMarks_length R S i x).trans hlen
      cases h : (receiptMarks R S i x)[j]? with
      | none =>
        have bad := List.getElem?_eq_none_iff.mp h
        omega
      | some b =>
        cases b
        · rfl
        · have bad := (received_move_bounds loc hx h).2 hlen
          omega
    exact ⟨middle 1 (by decide) (by decide), middle 2 (by decide) (by decide), middle 3 (by decide) (by decide)⟩
  · obtain ⟨e,T,x,rfl,hx,mv,hl⟩ := shortFirst
    refine ⟨x,hx,hl,?_⟩
    change false ∈ receiptMarks (chargeRule L (e::T) i orient) (e::T) i x
    simp only [receiptMarks,if_neg (Ne.symm mv),chargeRule_first_silent,List.mem_cons,true_or]


theorem receiptMarks_append (R : ChargeRule V) (S T : List (Swap V)) (i : Nat) (x : V) :
    receiptMarks R (S ++ T) i x = receiptMarks R S i x ++
      receiptMarks R T (i+S.length) (position S x) := by
  induction S generalizing x i with
  | nil => simp [receiptMarks,position]
  | cons e S ih =>
    have shift : i+1+S.length = i+(e::S).length := by simp; omega
    have h' := ih (i+1) (e.next x)
    rw [shift] at h'
    simp only [List.cons_append, receiptMarks, position]
    split
    · exact h'
    · exact congrArg (List.cons (R i (e.next x))) h'

/-- The receiving chip has a silent move whenever the actual opposite chip
is making its first move. There can be arbitrarily many earlier exchanges. -/
theorem silent_against_first_move {L : List V} {S P T : List (Swap V)} {i : Nat}
    {orient : V → Bool} {e : Swap V} {x y : V}
    (eq : S = P ++ e :: T) (moves : e.next (position P x) ≠ position P x)
    (other : position P y = e.next (position P x)) (first : itinerary P y = []) :
    false ∈ receiptMarks (chargeRule L S i orient) S i x := by
  let R := chargeRule L S i orient
  have silent : R (i+P.length) (e.next (position P x)) = false := by
    cases r : R (i+P.length) (e.next (position P x))
    · rfl
    · obtain ⟨z,_,p,hz,mark⟩ := chargeRule_opposite eq r
      have zy := position_injective P (p.trans other.symm)
      subst z
      have mv : e.next (position P y) ≠ position P y := by rw [hz,other]; exact Ne.symm moves
      obtain ⟨_,bad,_⟩ := selectedEvents_exchange_index eq mv mark
      rw [first] at bad
      cases hb : orient y <;> simp [firstMarked,hb] at bad
  change false ∈ receiptMarks R S i x
  rw [eq,receiptMarks_append]
  exact List.mem_append.mpr (Or.inr (by simp only [receiptMarks,if_neg (Ne.symm moves),silent,
    List.mem_cons,true_or]))

/-- Discharging with a silent move somewhere on a short chip. -/
theorem charge_bound_with_silent_move (L : List V) (nd : L.Nodup) (S : List (Swap V)) (i : Nat)
    (orient : V → Bool)
    (hs : ∀ e ∈ S, e.left ∈ L ∧ e.right ∈ L ∧ e.left ≠ e.right)
    (bound : ∀ x ∈ L, (itinerary S x).length ≤ 7)
    (loc : OppositeCapacity L S i orient)
    (slack : ∃ x ∈ L, (itinerary S x).length ≤ 4 ∧
      false ∈ receiptMarks (chargeRule L S i orient) S i x) :
    2*S.length < 6*L.length := by
  let R := chargeRule L S i orient
  apply concrete_discharge L nd R S i hs (chargeRule_sendsMove L S i orient) bound
    (fun _ hx => chargeRule_outgoing L S i orient hx) ?_ ?_ slack
  · intro x hx hlen hm
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
    have hh := (received_move_bounds loc hx hj).1
    omega
  · intro x hx hlen
    have middle (j : Nat) (hlo : 1 ≤ j) (hhi : j ≤ 3) : (receiptMarks R S i x)[j]? = some false := by
      have ml := (receiptMarks_length R S i x).trans hlen
      cases h : (receiptMarks R S i x)[j]? with
      | none =>
        have bad := List.getElem?_eq_none_iff.mp h
        omega
      | some b =>
        cases b
        · rfl
        · have bad := (received_move_bounds loc hx h).2 hlen
          omega
    exact ⟨middle 1 (by decide) (by decide), middle 2 (by decide) (by decide), middle 3 (by decide) (by decide)⟩

end Swap
end RainbowSix
