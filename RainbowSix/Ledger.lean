import RainbowSix.Schedule

namespace RainbowSix
namespace Swap

variable {V : Type} [DecidableEq V]

/-- At each exchange, a rule may mark either oriented departure. The index is
the time in the full schedule and the vertex is the position before the swap. -/
abbrev ChargeRule (V : Type) := Nat → V → Bool

def unitCharge (b : Bool) : Nat := if b then 1 else 0

def outgoing (rule : ChargeRule V) : List (Swap V) → Nat → V → Nat
  | [], _, _ => 0
  | e :: S, i, x => unitCharge (rule i x) + outgoing rule S (i+1) (e.next x)

def incoming (rule : ChargeRule V) : List (Swap V) → Nat → V → Nat
  | [], _, _ => 0
  | e :: S, i, x => unitCharge (rule i (e.next x)) + incoming rule S (i+1) (e.next x)

def sendsMove (rule : ChargeRule V) : List (Swap V) → Nat → Prop
  | [], _ => True
  | e :: S, i => (∀ x, rule i x = true → e.next x ≠ x) ∧ sendsMove rule S (i+1)

def receiptMarks (rule : ChargeRule V) : List (Swap V) → Nat → V → List Bool
  | [], _, _ => []
  | e :: S, i, x =>
    let y := e.next x
    if x = y then receiptMarks rule S (i+1) y else rule i y :: receiptMarks rule S (i+1) y

/-- Incoming and outgoing units agree because the opposite endpoint is the
image under a permutation. This counts the actual exchanges and does not
assume conservation as a separate inequality. -/
theorem charges_conserved (L : List V) (nd : L.Nodup) (R : ChargeRule V)
    (S : List (Swap V)) (i : Nat)
    (h : ∀ e ∈ S, e.left ∈ L ∧ e.right ∈ L) :
    (L.map (incoming R S i)).sum = (L.map (outgoing R S i)).sum := by
  induction S generalizing i with
  | nil => rfl
  | cons e S ih =>
    have he := h e (List.mem_cons_self _ _)
    have hS (f : Swap V) (hf : f ∈ S) := h f (List.mem_cons_of_mem _ hf)
    have per := e.perm_next L nd he.1 he.2
    have hc := sum_permutation (fun x => unitCharge (R i x)) per
    have ha := sum_permutation (incoming R S (i+1)) per
    have hb := sum_permutation (outgoing R S (i+1)) per
    simp only [List.map_map, Function.comp_def] at hc ha hb
    change (L.map (fun x => unitCharge (R i (e.next x)) + incoming R S (i+1) (e.next x))).sum =
      (L.map (fun x => unitCharge (R i x) + outgoing R S (i+1) (e.next x))).sum
    rw [sum_pointwise, sum_pointwise, hc, ha, hb, ih _ hS]

theorem receiptMarks_length (R : ChargeRule V) (S : List (Swap V)) (i : Nat) (x : V) :
    (receiptMarks R S i x).length = (itinerary S x).length := by
  induction S generalizing i x with
  | nil => rfl
  | cons e S ih =>
    by_cases h : x = e.next x
    · simpa only [receiptMarks,itinerary,if_pos h] using ih (i+1) (e.next x)
    · simpa only [receiptMarks,itinerary,if_neg h,List.length_cons] using
        congrArg Nat.succ (ih (i+1) (e.next x))

theorem incoming_eq_receiptMarks (R : ChargeRule V) (S : List (Swap V)) (i : Nat) (x : V)
    (h : sendsMove R S i) :
    incoming R S i x = ((receiptMarks R S i x).map unitCharge).sum := by
  induction S generalizing i x with
  | nil => rfl
  | cons e S ih =>
    have ht := ih (i+1) (e.next x) h.2
    by_cases he : x = e.next x
    · have hnot : R i (e.next x) = false := by
        cases hh : R i (e.next x)
        · rfl
        · exact ((h.1 _ hh) (by rw [e.next_involutive, ← he])).elim
      simpa only [incoming,receiptMarks,if_pos he,hnot,unitCharge,Bool.false_eq_true,
        if_false,Nat.zero_add] using ht
    · simp only [incoming,receiptMarks,if_neg he,List.map_cons,List.sum_cons,ht]

private theorem unit_sum_le (m : List Bool) : (m.map unitCharge).sum ≤ m.length := by
  induction m with
  | nil => simp
  | cons a m ih => cases a <;> simp [unitCharge] <;> omega

private theorem unit_sum_lt_of_false (m : List Bool) (hf : false ∈ m) :
    (m.map unitCharge).sum < m.length := by
  induction m with
  | nil => simp at hf
  | cons a m ih =>
    rcases List.mem_cons.mp hf with h | h
    · subst a
      have hh := unit_sum_le m
      simp [unitCharge]
      omega
    · have hh := ih h
      cases a <;> simp [unitCharge] <;> omega

private theorem unit_sum_zero_of_no_true (m : List Bool) (hn : true ∉ m) :
    (m.map unitCharge).sum = 0 := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    have h := List.ne_and_not_mem_of_not_mem_cons hn
    cases a
    · simp [unitCharge, ih h.2]
    · exact (h.1 rfl).elim

/-- The three internal steps of a five-step itinerary receive nothing. -/
def silentMiddle (m : List Bool) : Prop :=
  m[1]? = some false ∧ m[2]? = some false ∧ m[3]? = some false

private theorem unit_sum_two_of_five (m : List Bool) (hlen : m.length = 5)
    (h : silentMiddle m) : (m.map unitCharge).sum ≤ 2 := by
  obtain ⟨a, m1, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < m.length)
  obtain ⟨b, m2, rfl⟩ := List.exists_cons_of_length_pos (by simp only [List.length_cons] at hlen; omega : 0 < m1.length)
  obtain ⟨c, m3, rfl⟩ := List.exists_cons_of_length_pos (by simp only [List.length_cons] at hlen; omega : 0 < m2.length)
  obtain ⟨d, m4, rfl⟩ := List.exists_cons_of_length_pos (by simp only [List.length_cons] at hlen; omega : 0 < m3.length)
  obtain ⟨e, m5, rfl⟩ := List.exists_cons_of_length_pos (by simp only [List.length_cons] at hlen; omega : 0 < m4.length)
  have he : m5.length = 0 := by simp only [List.length_cons] at hlen; omega
  have hn : m5 = [] := by simpa using he
  subst m5
  have hh : b = false ∧ c = false ∧ d = false := by simpa [silentMiddle] using h
  obtain ⟨rfl,rfl,rfl⟩ := hh
  cases a <;> cases e <;> decide

/-- Turn assertions about the concrete charge rule into the global bound.
The assumptions separate the geometric work: length seven sends two;
receivers of length at least six are excluded; the internal three moves of each
five-step receiver are silent; and a short receiver has one silent move. -/
theorem concrete_discharge (L : List V) (nd : L.Nodup) (R : ChargeRule V)
    (S : List (Swap V)) (i : Nat)
    (hs : ∀ e ∈ S, e.left ∈ L ∧ e.right ∈ L ∧ e.left ≠ e.right)
    (hsend : sendsMove R S i)
    (bound : ∀ x ∈ L, (itinerary S x).length ≤ 7)
    (sender : ∀ x ∈ L, outgoing R S i x = if (itinerary S x).length = 7 then 2 else 0)
    (receiver : ∀ x ∈ L, 6 ≤ (itinerary S x).length → true ∉ receiptMarks R S i x)
    (receiverFive : ∀ x ∈ L, (itinerary S x).length = 5 → silentMiddle (receiptMarks R S i x))
    (strict : ∃ x ∈ L, (itinerary S x).length ≤ 4 ∧ false ∈ receiptMarks R S i x) :
    2 * S.length < 6 * L.length := by
  let recd := fun x => (⟨(itinerary S x).length,incoming R S i x⟩ : Chip)
  let chips := L.map recd
  have len : chips.length = L.length := List.length_map L recd
  have moves : (chips.map Chip.length).sum = 2 * S.length := by
    simpa [chips,recd,List.map_map,Function.comp_def] using sum_itineraries L nd S hs
  have funds : (chips.map Chip.received).sum = (chips.map Chip.sent).sum := by
    have balance := charges_conserved L nd R S i (fun e he => ⟨(hs e he).1,(hs e he).2.1⟩)
    have hb : (L.map (outgoing R S i)) = L.map (fun x => (recd x).sent) := by
      apply List.map_congr_left
      intro x hx
      exact sender x hx
    simpa only [chips,List.map_map,Function.comp_def] using balance.trans (congrArg List.sum hb)
  have limited (t : Chip) (ht : t ∈ chips) : t.length ≤ 7 := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    exact bound x hx
  have capacity (t : Chip) (ht : t ∈ chips) : t.received ≤ t.capacity := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    have hm := incoming_eq_receiptMarks R S i x hsend
    have hlen := receiptMarks_length R S i x
    by_cases hshort : (itinerary S x).length ≤ 4
    · apply Chip.short_capacity _ hshort
      change incoming R S i x ≤ (itinerary S x).length
      rw [hm,← hlen]
      exact unit_sum_le _
    · by_cases hfive : (itinerary S x).length = 5
      · apply Chip.five_capacity _ hfive
        change incoming R S i x ≤ 2
        rw [hm]
        exact unit_sum_two_of_five _ (hlen.trans hfive) (receiverFive x hx hfive)
      · have h6 : 6 ≤ (itinerary S x).length := by omega
        have hzero := unit_sum_zero_of_no_true _ (receiver x hx h6)
        have hi : incoming R S i x = 0 := hm.trans hzero
        change incoming R S i x ≤ _
        rw [hi]
        exact Nat.zero_le _
  have slack : ∃ t ∈ chips, t.received < t.capacity := by
    obtain ⟨x,hx,hl,hfalse⟩ := strict
    have hq := unit_sum_lt_of_false _ hfalse
    rw [← incoming_eq_receiptMarks R S i x hsend, receiptMarks_length] at hq
    exact ⟨recd x,List.mem_map.mpr ⟨x,hx,rfl⟩,Chip.strict_first_step _ hl hq⟩
  have hh := discharge chips limited funds capacity slack
  simpa only [moves,len] using hh

end Swap
end RainbowSix
