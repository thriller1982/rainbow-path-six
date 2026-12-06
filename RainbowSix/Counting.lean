/- Deletion identities adapted from the local rainbow-path-five proof. -/
import RainbowSix.Graph

namespace RainbowSix

private theorem counting_sum_append {A : Type} (f : A → Nat) (L R : List A) :
    ((L++R).map f).sum = (L.map f).sum + (R.map f).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.cons_append,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

private theorem counting_sum_add {A : Type} (L : List A) (f g : A → Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp [ih]; omega

private theorem counting_sum_bound {A : Type} (L : List A) (f : A → Nat) (C : Nat)
    (h : ∀ x ∈ L, f x ≤ C) : (L.map f).sum ≤ C * L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha := h a (List.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem counting_perm_sum {A : Type} {L R : List A} (f : A → Nat)
    (h : L.Perm R) : (L.map f).sum = (R.map f).sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [ih]
  | swap _ _ _ => simp; omega
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem counting_sum_erase {A : Type} [DecidableEq A] (L : List A)
    (hnd : L.Nodup) {a : A} (ha : a ∈ L) (f : A → Nat) :
    ((L.filter (fun x => x != a)).map f).sum + f a = (L.map f).sum := by
  rw [← hnd.erase_eq_filter]
  have h := counting_perm_sum f (List.perm_cons_erase ha)
  simp only [List.map_cons,List.sum_cons] at h
  omega

private theorem counting_indicator {A : Type} (L : List A) (p : A → Bool) :
    (L.map (fun x => if p x then 1 else 0)).sum = (L.filter p).length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases h : p a <;> simp [List.filter_cons,h,ih] <;> omega

private theorem counting_nodup_append {A : Type} {L R : List A}
    (hL : L.Nodup) (hR : R.Nodup) (hd : ∀ x ∈ L, x ∉ R) :
    (L++R).Nodup := by
  induction L with
  | nil => simpa
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    rw [List.cons_append,List.nodup_cons]
    refine ⟨?_,ih hL.2 (fun x hx => hd x (List.mem_cons_of_mem _ hx))⟩
    intro ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hL.1 ha
    · exact hd a (List.mem_cons_self _ _) ha

theorem counting_perm_from_nodup {A : Type} [DecidableEq A] {L R : List A}
    (hL : L.Nodup) (hR : R.Nodup) (hm : ∀ x, x ∈ L ↔ x ∈ R) :
    L.Perm R := by
  induction L generalizing R with
  | nil =>
    have hr : R = [] := by
      cases R with
      | nil => rfl
      | cons a t =>
        have bad := (hm a).mpr (List.mem_cons_self _ _)
        simp at bad
    simp [hr]
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    have ha := (hm a).mp (List.mem_cons_self _ _)
    have htail : t.Perm (R.erase a) := by
      apply ih hL.2 (hR.sublist (List.erase_sublist _ _))
      intro x
      by_cases hxa : x = a
      · subst x
        rw [hR.erase_eq_filter]
        simp [hL.1]
      · rw [List.mem_erase_of_ne hxa, ← hm x, List.mem_cons]
        simp [hxa]
    exact (List.Perm.cons a htail).trans (List.perm_cons_erase ha).symm

section GraphCounting

variable {V : Type} [DecidableEq V]

/-- Exactly one vertex is removed by deleting a listed vertex. -/
theorem erase_card_succ (G : Graph V) {v : V} (hv : v ∈ G.vertices) :
    (G.erase v).vertices.length + 1 = G.vertices.length := by
  change (G.vertices.filter (fun x => x != v)).length + 1 = G.vertices.length
  rw [← G.nodup_vertices.erase_eq_filter, List.length_erase_of_mem hv]
  have := List.length_pos_of_mem hv
  omega

private theorem neighbors_erase_of_ne (G : Graph V) {u v : V} (h : u ≠ v) :
    (G.erase v).neighbors u = (G.neighbors u).filter (fun x => x != v) := by
  have hh : (u != v) = true := by simpa using h
  simp [Graph.erase,Graph.neighbors,hh,List.filter_filter,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

private theorem degree_erase_add_indicator (G : Graph V) {u v : V} (h : u ≠ v) :
    (G.erase v).deg u + (if G.adj u v then 1 else 0) = G.deg u := by
  have hn := neighbors_erase_of_ne G h
  have hnd : (G.neighbors u).Nodup := G.nodup_vertices.filter _
  unfold Graph.deg
  rw [hn]
  cases hadj : G.adj u v with
  | false =>
    rw [List.filter_eq_self.mpr ?_]
    · simp [hadj]
    · intro x hx
      by_cases hxv : x = v
      · subst x
        have hbad := (List.mem_filter.mp hx).2
        simp [hadj] at hbad
      · simp [hxv]
  | true =>
    have hv : v ∈ G.neighbors u := List.mem_filter.mpr ⟨(G.ends hadj).2, hadj⟩
    rw [← hnd.erase_eq_filter,List.length_erase_of_mem hv]
    simp only [hadj, if_true]
    have := List.length_pos_of_mem hv
    omega

/-- Deleting a vertex removes its degree from each side of the degree sum. -/
theorem degreeSum_erase_add (G : Graph V) {v : V} (hv : v ∈ G.vertices) :
    (G.erase v).degreeSum + 2 * G.deg v = G.degreeSum := by
  let R := G.vertices.filter (fun x => x != v)
  let f := (G.erase v).deg
  let g := fun x => if G.adj x v then 1 else 0
  have hR : (G.erase v).vertices = R := rfl
  have hcount : (R.map g).sum = G.deg v := by
    unfold g
    rw [counting_indicator]
    unfold R Graph.deg Graph.neighbors
    rw [List.filter_filter]
    apply congrArg List.length
    congr 1
    funext x
    rw [G.symm x v]
    by_cases h : x = v
    · subst x; simp [G.loopless]
    · simp [h]
  have hEq : (R.map (fun x => f x + g x)).sum = (R.map G.deg).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    apply degree_erase_add_indicator
    simpa using (List.mem_filter.mp hx).2
  rw [counting_sum_add, hcount] at hEq
  have hwhole := counting_sum_erase G.vertices G.nodup_vertices hv G.deg
  change (R.map G.deg).sum + G.deg v = G.degreeSum at hwhole
  have herase : (G.erase v).degreeSum = (R.map f).sum := by
    simp [Graph.degreeSum,hR,f]
  omega

end GraphCounting
end RainbowSix
