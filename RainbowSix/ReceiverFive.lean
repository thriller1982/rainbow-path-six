import RainbowSix.Opposite

namespace RainbowSix
namespace Graph

variable {V : Type} (G : Graph V)

private theorem take_full_prefix (C D : List V) (k : Nat) :
    (C ++ D).take (C.length+k) = C ++ D.take k := by
  induction C with
  | nil => simp
  | cons a C ih =>
    simp only [List.cons_append,List.length_cons]
    rw [show C.length+1+k = (C.length+k)+1 by omega,List.take_succ_cons,ih]

/-- An interior exchange of a six-step receiver stays interior in some
contiguous five-step subtrace. The preserved exchange index lies in 1..3. -/
theorem opposite_receiver_five (C D : List V) (x y : V)
    (h : G.OrderedWalk (C ++ y::x::D)) (len : (C ++ y::x::D).length = 7)
    (lo : 1 ≤ C.length) (hi : C.length ≤ 4) :
    ∃ C' D' : List V, G.OrderedWalk (C' ++ y::x::D') ∧
      (C' ++ y::x::D').length = 6 ∧ 1 ≤ C'.length ∧ C'.length ≤ 3 ∧
        ((C' ++ y::x::D') = (C ++ y::x::D).take 6 ∨
         (C' ++ y::x::D') = (C ++ y::x::D).tail) := by
  by_cases small : C.length ≤ 3
  · have total : C.length + (4-C.length+2) = 6 := by omega
    have ep : (C ++ y::x::D).take 6 = C ++ y::x::D.take (4-C.length) := by
      rw [← total,take_full_prefix]
      rfl
    refine ⟨C,D.take (4-C.length),ep ▸ (G.orderedWalk_take h 6),?_,lo,small,Or.inl ep.symm⟩
    rw [← ep,List.length_take,len]
    rfl
  · cases C with
    | nil => simp at lo
    | cons a C =>
      have hp := G.orderedWalk_tail (v := a) (p := C ++ y::x::D) h
      refine ⟨C,D,hp,?_,?_,?_,Or.inr rfl⟩ <;>
        simp only [List.cons_append,List.length_cons,List.length_append] at len hi small ⊢ <;> omega

end Graph
end RainbowSix

