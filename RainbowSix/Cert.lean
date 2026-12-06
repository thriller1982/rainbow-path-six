import RainbowSix.Check

namespace RainbowSix.Cert

open RainbowSix.Check

/-- One step permitted by the palette and the order, before checking simple
rainbow paths. This step may use an existing edge in the explored graph. -/
structure Move where
  axis : Nat
  color : Nat
  newEdge : Bool
  deriving BEq, Repr

def eligible (back : Bool) (bound : Nat) (used : List Nat) (c : Nat) : Bool :=
  !used.contains c && timeOK back bound c

def moves (back : Bool) (s : State) (u bound : Nat) (used : List Nat) : List Move :=
  (List.range (s.axes+1)).flatMap fun d =>
    let v := vertexOnAxis u d
    match edgeColor s.edges u v with
    | some c => if eligible back bound used c then [⟨d,c,false⟩] else []
    | none => ((List.range (s.colors+1)).filter fun c =>
        eligible back bound used c && fresh s.edges u v c).map fun c => ⟨d,c,true⟩

def feasible (s : State) (u : Nat) (m : Move) : Bool :=
  !m.newEdge || !(through s.edges ⟨u, vertexOnAxis u m.axis, m.color⟩)

def moveState (s : State) (u : Nat) (m : Move) : State :=
  if m.newEdge then s.insert u m.axis m.color else s

def moveBound (bound : Nat) (m : Move) : Nat :=
  if m.color < 7 then m.color else bound

def step (back : Bool) (s : State) (u bound : Nat) (used : List Nat)
    (done : State → Nat → Nat → List Nat → Bool) : Bool :=
  (moves back s u bound used).any fun m =>
    feasible s u m && done (moveState s u m) (vertexOnAxis u m.axis)
      (moveBound bound m) (m.color::used)

def finish : List Bool → State → Nat → Nat → Nat → Nat → List Nat → Bool
  | [], _, _, _, _, _, _ => true
  | true::pl, s, x, b, y, f, cs =>
    step true s x b cs fun t v o ds => finish pl t v o y f ds
  | false::pl, s, x, b, y, f, cs =>
    step false s y f cs fun t v o ds => finish pl t x b v o ds

def oppositePlan (s : State) (root : List Nat) (i : Nat) (pl : List Bool) : Bool :=
  finish pl s root[i+1]! i root[i]! i [i]

end RainbowSix.Cert