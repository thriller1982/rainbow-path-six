import RainbowSix.Cert

namespace RainbowSix.Cert
open RainbowSix.Check

/-- Only the extreme shared positions remain after the five-step reduction. -/
def cPlan (_w : Nat) (rev : Bool) (_i _j : Nat) : List Bool :=
  List.replicate 5 (!rev)

/-- Choose a fixed interleaving with the required counts. Search order changes
only the order in which the two arms are exposed. -/
def dPlan (w : Nat) (rev : Bool) (i j : Nat) : List Bool :=
  match w,rev,i,j with
  | 5,false,3,1 => [false,false,true,false]
  | 5,false,3,2 => [false,false,true,true]
  | 5,false,3,3 => [true,true,true,false]
  | 5,false,4,1 => [false,true,false,false]
  | 5,false,4,2 => [false,true,true,false]
  | 5,false,4,3 => [false,true,true,true]
  | 5,true,2,1 => [true,false,false,false]
  | 5,true,2,2 => [true,true,false,false]
  | 5,true,2,3 => [true,true,true,false]
  | 5,true,3,1 => [false,false,false,true]
  | 5,true,3,2 => [true,true,false,false]
  | 5,true,3,3 => [true,true,true,false]
  | 6,false,3,1 => [false,false,true,false]
  | 6,false,3,2 => [false,false,true,true]
  | 6,false,3,3 => [true,true,true,false]
  | 6,false,4,1 => [false,true,false,false]
  | 6,false,4,2 => [false,true,true,false]
  | 6,false,4,3 => [false,true,true,true]
  | 6,true,2,1 => [true,false,false,false]
  | 6,true,2,2 => [true,true,false,false]
  | 6,true,2,3 => [true,true,true,false]
  | 6,true,3,1 => [false,false,false,true]
  | 6,true,3,2 => [true,true,false,false]
  | 6,true,3,3 => [true,true,true,false]
  | 12,false,3,1 => [false,false,true,false]
  | 12,false,3,2 => [false,false,true,true]
  | 12,false,3,3 => [true,true,true,false]
  | 12,false,4,1 => [false,true,false,false]
  | 12,false,4,2 => [false,true,true,false]
  | 12,false,4,3 => [false,true,true,true]
  | 12,true,2,1 => [true,false,false,false]
  | 12,true,2,2 => [true,true,false,false]
  | 12,true,2,3 => [true,true,true,false]
  | 12,true,3,1 => [false,false,false,true]
  | 12,true,3,2 => [true,true,false,false]
  | 12,true,3,3 => [true,true,true,false]
  | 20,false,3,1 => [false,false,true,false]
  | 20,false,3,2 => [false,false,true,true]
  | 20,false,3,3 => [true,true,true,false]
  | 20,false,4,1 => [false,true,false,false]
  | 20,false,4,2 => [false,true,true,false]
  | 20,false,4,3 => [false,true,true,true]
  | 20,true,2,1 => [true,false,false,false]
  | 20,true,2,2 => [true,true,false,false]
  | 20,true,2,3 => [true,true,true,false]
  | 20,true,3,1 => [false,false,false,true]
  | 20,true,3,2 => [true,true,false,false]
  | 20,true,3,3 => [true,true,true,false]
  | _,_,_,_ => []

theorem cPlan_count {w : Nat} {rev : Bool} {i j : Nat}
    (_hw : w∈tailEnds) (_hi : i∈innerIndices rev)
    (he : (rev=false ∧ i=4 ∧ j=5) ∨ (rev=true ∧ i=2 ∧ j=0)) :
    (cPlan w rev i j).count true = j ∧ (cPlan w rev i j).count false = 5-j := by
  rcases he with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩

theorem dPlan_count {w : Nat} {rev : Bool} {i j : Nat}
    (hw : w∈tailEnds) (hi : i∈innerIndices rev) (hj1 : 1≤j) (hj3 : j≤3) :
    (dPlan w rev i j).count true = j ∧ (dPlan w rev i j).count false = 4-j := by
  have hj : j=1 ∨ j=2 ∨ j=3 := by omega
  simp only [tailEnds,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> cases rev <;>
    simp [innerIndices] at hi <;> rcases hi with rfl | rfl <;>
    rcases hj with rfl | rfl | rfl <;> decide

end RainbowSix.Cert