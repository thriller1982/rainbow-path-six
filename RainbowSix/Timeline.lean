import RainbowSix.Opposite

namespace RainbowSix
namespace Graph

variable {V : Type} (G : Graph V)

/-- The vertices of one arm in traversal order, not including its starting
vertex. Its colors start strictly below the bound and decrease if back=true;
otherwise they start strictly above the bound and increase. -/
def Arm (back : Bool) (bound : Nat) (u : V) : List V → Prop
  | [] => True
  | v :: tail =>
    G.adj u v = true ∧
      (if back then G.color u v < bound else bound < G.color u v) ∧
      Arm back (G.color u v) v tail

theorem orderedWalk_prefix (p q : List V) (h : G.OrderedWalk (p ++ q)) :
    G.OrderedWalk p :=
  ⟨G.walk_prefix p q h.1, List.Pairwise.sublist (G.colors_prefix p q) h.2⟩

private theorem forward_arm (B : List V) (x : V) (bound : Nat)
    (w : G.walk (x::B))
    (h : (bound :: G.pathColors (x::B)).Pairwise (· < ·)) :
    G.Arm false bound x B := by
  induction B generalizing x bound with
  | nil => trivial
  | cons y B ih =>
    change (bound :: G.color x y :: G.pathColors (y::B)).Pairwise (· < ·) at h
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp h
    exact ⟨w.1,first _ (List.mem_cons_self _ _),ih y (G.color x y) w.2 tail⟩

private theorem backward_arm_aux (R : List V) (x y : V)
    (h : G.OrderedWalk (R.reverse ++ [x,y])) :
    G.Arm true (G.color x y) x R := by
  induction R generalizing x y with
  | nil => trivial
  | cons z R ih =>
    have h' : G.OrderedWalk (R.reverse ++ z::x::[y]) := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h
    have pref : G.OrderedWalk (R.reverse ++ [z,x]) := by
      apply G.orderedWalk_prefix _ [y]
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h'
    have arms := (G.walk_split_at R.reverse z [x,y]).mp h'.1
    have e : G.adj z x = true := arms.2.1
    have pal := h'.2
    rw [G.colors_split_at R.reverse z [x,y]] at pal
    have pair : ([G.color z x,G.color x y] : List Nat).Pairwise (· < ·) :=
      (List.pairwise_append.mp pal).2.1
    have lt : G.color z x < G.color x y :=
      (List.pairwise_cons.mp pair).1 _ (by simp)
    change G.adj x z = true ∧ G.color x z < G.color x y ∧
      G.Arm true (G.color x z) z R
    rw [G.color_symm x z]
    exact ⟨G.flip e,lt,ih z x pref⟩

/-- Cut an increasing edge-colored walk at a named edge, reversing its prefix
to get a decreasing arm and retaining the increasing suffix. -/
theorem orderedWalk_arms (A B : List V) (x y : V)
    (h : G.OrderedWalk (A ++ x::y::B)) :
    G.Arm true (G.color x y) x A.reverse ∧ G.Arm false (G.color x y) y B := by
  have pref : G.OrderedWalk (A ++ [x,y]) := by
    apply G.orderedWalk_prefix _ B
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h
  have hback : G.Arm true (G.color x y) x A.reverse := by
    apply G.backward_arm_aux A.reverse x y
    simpa only [List.reverse_reverse] using pref
  obtain ⟨_,hsuffix⟩ := (G.walk_split_at A x (y::B)).mp h.1
  have pal := h.2
  rw [G.colors_split_at A x (y::B)] at pal
  have p := (List.pairwise_append.mp pal).2.1
  exact ⟨hback,G.forward_arm B y (G.color x y) hsuffix.2 p⟩

/-- Explicit order of the seven colors when traversing the square and its
two tails, starting at the end of the long tail. -/
theorem pathColors_square_seven_forward (w u a b c d z : V) :
    G.pathColors [w,u,a,b,c,d,a,z] =
      [G.color w u,G.color u a,G.color a b,G.color b c,G.color c d,G.color d a,G.color a z] := rfl

theorem pathColors_square_seven_backward (w u a b c d z : V) :
    G.pathColors [z,a,d,c,b,a,u,w] =
      [G.color z a,G.color a d,G.color d c,G.color c b,G.color b a,G.color a u,G.color u w] := rfl

theorem pathColors_square_seven_reverse (w u a b c d z : V) :
    G.pathColors [z,a,d,c,b,a,u,w] = (G.pathColors [w,u,a,b,c,d,a,z]).reverse := by
  rw [G.pathColors_square_seven_forward,G.pathColors_square_seven_backward]
  change [G.color z a,G.color a d,G.color d c,G.color c b,G.color b a,G.color a u,G.color u w] =
    [G.color a z,G.color d a,G.color c d,G.color b c,G.color a b,G.color u a,G.color w u]
  rw [G.color_symm z a,G.color_symm a d,G.color_symm d c,G.color_symm c b,
    G.color_symm b a,G.color_symm a u,G.color_symm u w]

end Graph

theorem indexOf_lt_indexOf_iff_of_strict {l : List Nat} (ord : l.Pairwise (· < ·))
    {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) :
    l.indexOf a < l.indexOf b ↔ a < b := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    by_cases ca : c = a
    · subst a
      by_cases cb : c = b
      · subst b; simp
      · have mb := (List.mem_cons.mp hb).resolve_left (Ne.symm cb)
        have lt := head b mb
        have bb : (c == b) = false := beq_false_of_ne cb
        simp [List.indexOf_cons,bb,lt]
    · have ma := (List.mem_cons.mp ha).resolve_left (Ne.symm ca)
      have ba : (c == a) = false := beq_false_of_ne ca
      by_cases cb : c = b
      · subst b
        have lt := head a ma
        simp [List.indexOf_cons,ba,Nat.not_lt_of_ge (Nat.le_of_lt lt)]
      · have mb := (List.mem_cons.mp hb).resolve_left (Ne.symm cb)
        have bb : (c == b) = false := beq_false_of_ne cb
        simpa [List.indexOf_cons,ba,bb] using ih tail ma mb

end RainbowSix
