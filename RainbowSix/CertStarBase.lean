import RainbowSix.CertSound
import RainbowSix.CertPlans

namespace RainbowSix.Cert
open RainbowSix.Check

/-- Exact enumeration of the forced color edges of the long-tip star. -/
def starOptions (w c : Nat) (s : State) : List Nat :=
  (List.range (s.axes+1)).filter (fun d => s.addOK w d c)

def starStates (w : Nat) : List Nat → State → List State
  | [], s => [s]
  | c::cs, s => (starOptions w c s).flatMap (fun d => starStates w cs (s.insert w d c))

theorem fillStar_eq_any (w : Nat) (cs : List Nat) (s : State) (done : State → Bool) :
    fillStar w cs s done = (starStates w cs s).any done := by
  induction cs generalizing s with
  | nil => simp [fillStar,starStates]
  | cons c cs ih =>
    simp only [fillStar,starStates,starOptions,List.any_flatMap,List.any_filter]
    apply congrArg ((List.range (s.axes+1)).any)
    funext d
    exact congrArg (fun x => s.addOK w d c && x) (ih (s.insert w d c))

end RainbowSix.Cert