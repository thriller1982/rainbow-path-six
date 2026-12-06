import Init

namespace RainbowSix.Check

structure Edge where
  u : Nat
  v : Nat
  c : Nat
  deriving BEq, Repr

abbrev Edges := List Edge

def Edge.from (e : Edge) (u : Nat) : Option (Nat × Nat) :=
  if u == e.u then some (e.v, e.c) else if u == e.v then some (e.u, e.c) else none

def incident (g : Edges) (u : Nat) : List (Nat × Nat) := g.filterMap (·.from u)

def edgeColor (g : Edges) (u v : Nat) : Option Nat :=
  (incident g u).findSome? (fun p => if p.1 == v then some p.2 else none)

def vertexOnAxis (u d : Nat) : Nat := u ^^^ (1 <<< d)

def fresh (g : Edges) (u v c : Nat) : Bool :=
  !(incident g u).any (fun p => p.1 == v || p.2 == c) &&
  !(incident g v).any (fun p => p.2 == c)

def stretch (g : Edges) : Nat → Nat → List Nat → List Nat →
    (Nat → List Nat → List Nat → Bool) → Bool
  | 0, u, vertices, colors, done => done u vertices colors
  | k+1, u, vertices, colors, done =>
      (incident g u).any fun (v,c) =>
        !vertices.contains v && !colors.contains c &&
          stretch g k v (v::vertices) (c::colors) done

def through (g : Edges) (e : Edge) : Bool :=
  (List.range 6).any fun k =>
    stretch g k e.u [e.u,e.v] [e.c] fun _ vertices colors =>
      stretch g (5-k) e.v vertices colors fun _ _ _ => true

structure State where
  edges : Edges
  axes : Nat
  colors : Nat
  deriving Repr

def State.insert (s : State) (u d c : Nat) : State :=
  ⟨⟨u, vertexOnAxis u d, c⟩ :: s.edges, max s.axes (d+1), max s.colors (c+1)⟩

def State.addOK (s : State) (u d c : Nat) : Bool :=
  let v := vertexOnAxis u d
  fresh s.edges u v c && !(through s.edges ⟨u,v,c⟩)

def degreeFinish : Nat → State → List Nat → Nat → Bool
  | _, _, [], _ => true
  | 0, _, _::_, _ => false
  | k+1, s, u::remaining, minAxis =>
    if 4 ≤ (incident s.edges u).length then degreeFinish k s remaining 0
    else (List.range (s.axes+1)).any fun d =>
      minAxis ≤ d && (List.range (s.colors+1)).any fun c =>
        s.addOK u d c && degreeFinish k (s.insert u d c) (u::remaining) (d+1)

def square : Edges := [⟨0,1,0⟩,⟨1,3,1⟩,⟨3,2,2⟩,⟨2,0,3⟩]
def theta : State := ⟨[⟨0,1,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨0,4,4⟩,⟨4,5,5⟩,⟨5,1,6⟩],3,7⟩

def firstTailAxes : List Nat := [0,1,3,4]
def secondTailAxes (j : Nat) : List Nat := if j == 4 then [0,1,2,4,5] else [0,1,2,4]

def eight (j k : Nat) : State × List Nat :=
  let w := vertexOnAxis 4 j
  let z := vertexOnAxis 8 k
  (⟨square ++ [⟨0,4,4⟩,⟨4,w,5⟩,⟨0,8,6⟩,⟨8,z,7⟩], max 4 (max (j+1) (k+1)), 8⟩,[w,z,3])

def lemmaA : Bool := firstTailAxes.all fun j =>
  (secondTailAxes j).all fun k =>
    vertexOnAxis 4 j == vertexOnAxis 8 k ||
      !(degreeFinish 11 (eight j k).1 (eight j k).2 0)

def lemmaB : Bool := !(degreeFinish 13 theta [0,1,2,3,4] 0)

def fromRoute : Nat → List Nat → Edges
  | c, u :: v :: vs => ⟨u,v,c⟩ :: fromRoute (c+1) (v::vs)
  | _, _ => []

def tailEnds : List Nat := [5,6,12,20]

def sevenRoute (w : Nat) (rev : Bool) : List Nat :=
  let root := [w,4,0,1,3,2,0,8]
  if rev then root.reverse else root

def seven (w : Nat) (rev : Bool) : State :=
  ⟨fromRoute 0 (sevenRoute w rev), if w == 20 then 5 else 4, 7⟩

def innerIndices (rev : Bool) : List Nat := if rev then [2,3] else [3,4]
def starColors (rev : Bool) : List Nat := if rev then [2,3,5] else [1,3,4]

def timeOK (backward : Bool) (bound c : Nat) : Bool :=
  7 ≤ c || (if backward then c < bound else bound < c)

def extend (backward : Bool) : Nat → State → Nat → Nat → List Nat →
    (State → List Nat → Bool) → Bool
  | 0, s, _, _, used, done => done s used
  | k+1, s, u, bound, used, done =>
    (List.range (s.axes+1)).any fun d =>
      let v := vertexOnAxis u d
      let move := fun (t : State) (c : Nat) =>
        !used.contains c && timeOK backward bound c &&
          extend backward k t v (if c < 7 then c else bound) (c::used) done
      match edgeColor s.edges u v with
      | some c => move s c
      | none => (List.range (s.colors+1)).any fun c => s.addOK u d c && move (s.insert u d c) c

def opposite (s : State) (root : List Nat) (i j k : Nat) : Bool :=
  let x := root[i]!
  let y := root[i+1]!
  extend true j s y i [i] fun t cs => extend false k t x i cs fun _ _ => true

def cCase (w : Nat) (rev : Bool) (i : Nat) : Bool :=
  (List.range 6).all fun j =>
    if i ≤ j+2 && j ≤ i+1 then !(opposite (seven w rev) (sevenRoute w rev) i j (5-j)) else true

def lemmaC : Bool := tailEnds.all fun w =>
  [false,true].all fun rev => (innerIndices rev).all (cCase w rev)

def fillStar (w : Nat) : List Nat → State → (State → Bool) → Bool
  | [], s, done => done s
  | c::cs, s, done =>
    (List.range (s.axes+1)).any fun d =>
      s.addOK w d c && fillStar w cs (s.insert w d c) done

def dCase (w : Nat) (rev : Bool) (i : Nat) : Bool :=
  !(fillStar w (starColors rev) (seven w rev) fun s =>
    [1,2,3].any fun j => opposite s (sevenRoute w rev) i j (4-j))

def lemmaD : Bool := tailEnds.all fun w =>
  [false,true].all fun rev => (innerIndices rev).all (dCase w rev)

/-- For the rainbow theta with the seven colors numbered as in theta,
these pairs of extra colors at 2 and 4 make a six-edge path unless the
extra edges share their endpoint. At most one listed pair can share the
unique common neighbor outside the support. -/
def thetaConflicts : List (Nat × Nat) :=
  [(4,1),(3,2),(4,2),(5,1),(5,6)]

def thetaConflictCount (a b c d : Nat) : Nat :=
  (thetaConflicts.filter (fun p =>
    (p.1 == a || p.1 == b) && (p.2 == c || p.2 == d))).length

/-- All 3-by-3 choices of unordered two-color palettes, with sorted
representatives. The palettes with a unique collision are forced. -/
theorem theta_colorPairs (a b c d : Nat)
    (ha : a = 3 ∨ a = 4 ∨ a = 5) (hb : b = 3 ∨ b = 4 ∨ b = 5)
    (hc : c = 1 ∨ c = 2 ∨ c = 6) (hd : d = 1 ∨ d = 2 ∨ d = 6)
    (hab : a < b) (hcd : c < d)
    (hlim : thetaConflictCount a b c d ≤ 1) :
    a = 3 ∧ b = 4 ∧ c = 1 ∧ d = 6 := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl
  all_goals first
    | exact ⟨rfl,rfl,rfl,rfl⟩
    | exact False.elim ((by decide : ¬ (_ < _)) hab)
    | exact False.elim ((by decide : ¬ (_ < _)) hcd)
    | exact False.elim ((by decide : ¬ (thetaConflictCount _ _ _ _ ≤ 1)) hlim)

/-- Propositional interpretation of a continuation-passing stretch. The
given sets include the endpoints and colors already used by the other arm. -/
inductive Stretch (g : Edges) (done : Nat → List Nat → List Nat → Prop) :
    Nat → Nat → List Nat → List Nat → Prop
  | stop {u vs cs} : done u vs cs → Stretch g done 0 u vs cs
  | step {k u vs cs v c} : (v,c) ∈ incident g u →
      v ∉ vs → c ∉ cs → Stretch g done k v (v::vs) (c::cs) →
      Stretch g done (k+1) u vs cs

@[simp] private theorem contains_false_iff (xs : List Nat) (x : Nat) :
    xs.contains x = false ↔ x ∉ xs := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp [ih]

theorem stretch_true_iff (g : Edges) (done : Nat → List Nat → List Nat → Bool)
    (k u : Nat) (vertices colors : List Nat) :
    stretch g k u vertices colors done = true ↔
      Stretch g (fun u v c => done u v c = true) k u vertices colors := by
  induction k generalizing u vertices colors with
  | zero =>
    constructor
    · intro hd; exact Stretch.stop hd
    · intro h
      cases h with | stop hd => exact hd
  | succ k ih =>
    simp only [stretch, List.any_eq_true]
    constructor
    · rintro ⟨⟨v,c⟩, hm, hp⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', 
        contains_false_iff] at hp
      exact Stretch.step hm hp.1.1 hp.1.2 ((ih _ _ _).mp hp.2)
    · intro h
      cases h with
      | step hm hv hc ht =>
        refine ⟨(_, _),hm,?_⟩
        have hrec := (ih _ _ _).mpr ht
        simp only [Bool.and_eq_true, Bool.not_eq_true', contains_false_iff]; exact ⟨⟨hv,hc⟩,hrec⟩

/-- Stage the bounded degree check so the kernel need not unfold the entire
search tree in one conversion. Each child list below is checked against
these exact candidates; an omitted child is therefore not trusted. -/
def candidateChoices (s : State) (u minAxis : Nat) : List (Nat × Nat) :=
  ((List.range (s.axes+1)).filter (fun d => minAxis ≤ d)).flatMap fun d =>
    ((List.range (s.colors+1)).filter (fun c => s.addOK u d c)).map (fun c => (d,c))

private theorem degreeFinish_skip (k : Nat) (s : State) (u : Nat) (rest : List Nat)
    (lo : Nat) (hd : 4 ≤ (incident s.edges u).length) :
    degreeFinish (k+1) s (u::rest) lo = degreeFinish k s rest 0 := by
  simp [degreeFinish,hd]

private theorem any_map_general {α β : Type} {l : List α} {f : α → β} {p : β → Bool} :
    (l.map f).any p = l.any (p ∘ f) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.any_cons, Function.comp_apply, ih]

private theorem degreeFinish_exhaust (k : Nat) (s : State) (u : Nat) (rest : List Nat)
    (lo : Nat) (cs : List (Nat × Nat)) (hd : ¬ 4 ≤ (incident s.edges u).length)
    (hc : candidateChoices s u lo = cs)
    (all : ∀ p ∈ cs, degreeFinish k (s.insert u p.1 p.2) (u::rest) (p.1+1) = false) :
    degreeFinish (k+1) s (u::rest) lo = false := by
  rw [degreeFinish, if_neg hd]
  let f := fun (p : Nat × Nat) => degreeFinish k (s.insert u p.1 p.2) (u::rest) (p.1+1)
  have he : (candidateChoices s u lo).any f =
      (List.range (s.axes+1)).any (fun d => lo ≤ d &&
        (List.range (s.colors+1)).any (fun c => s.addOK u d c && f (d,c))) := by
    simp [candidateChoices, Function.comp_def]
    congr 1
    funext d
    exact congrArg (fun x => decide (lo ≤ d) && x)
      ((any_map_general (l := (List.range (s.colors+1)).filter (fun c => s.addOK u d c))
          (f := fun c => (d,c)) (p := f)).trans
        (List.any_filter (l := List.range (s.colors+1)) (p := fun c => s.addOK u d c)
          (q := fun c => f (d,c))))
  rw [← he,hc]
  cases h : cs.any f with
  | false => rfl
  | true =>
    obtain ⟨p,hp,ht⟩ := List.any_eq_true.mp h
    change degreeFinish k (s.insert u p.1 p.2) (u::rest) (p.1+1) = true at ht
    rw [all _ hp] at ht
    contradiction

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem thetaOptions_0 :
    candidateChoices ((((theta).insert 2 2 3).insert 2 3 4).insert 4 1 6) 4 2 = [] := by rfl

private theorem noTheta_0 :
    degreeFinish 2 ((((theta).insert 2 2 3).insert 2 3 4).insert 4 1 6) [4] 2 = false := by
  refine degreeFinish_exhaust 1 ((((theta).insert 2 2 3).insert 2 3 4).insert 4 1 6) 4 [] 2 [] (by decide) thetaOptions_0 ?_
  intro p hp
  simp at hp

private theorem thetaOptions_1 :
    candidateChoices ((((theta).insert 2 2 3).insert 2 3 4).insert 4 3 6) 4 4 = [] := by rfl

private theorem noTheta_1 :
    degreeFinish 2 ((((theta).insert 2 2 3).insert 2 3 4).insert 4 3 6) [4] 4 = false := by
  refine degreeFinish_exhaust 1 ((((theta).insert 2 2 3).insert 2 3 4).insert 4 3 6) 4 [] 4 [] (by decide) thetaOptions_1 ?_
  intro p hp
  simp at hp

private theorem thetaOptions_2 :
    candidateChoices ((((theta).insert 2 2 3).insert 2 3 4).insert 4 4 6) 4 5 = [] := by rfl

private theorem noTheta_2 :
    degreeFinish 2 ((((theta).insert 2 2 3).insert 2 3 4).insert 4 4 6) [4] 5 = false := by
  refine degreeFinish_exhaust 1 ((((theta).insert 2 2 3).insert 2 3 4).insert 4 4 6) 4 [] 5 [] (by decide) thetaOptions_2 ?_
  intro p hp
  simp at hp

private theorem thetaOptions_3 :
    candidateChoices (((theta).insert 2 2 3).insert 2 3 4) 4 0 = [(1,6),(3,6),(4,6)] := by rfl

private theorem noTheta_3 :
    degreeFinish 3 (((theta).insert 2 2 3).insert 2 3 4) [4] 0 = false := by
  refine degreeFinish_exhaust 2 (((theta).insert 2 2 3).insert 2 3 4) 4 [] 0 [(1,6),(3,6),(4,6)] (by decide) thetaOptions_3 ?_
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact noTheta_0
  · exact noTheta_1
  · exact noTheta_2

private theorem noTheta_4 :
    degreeFinish 4 (((theta).insert 2 2 3).insert 2 3 4) [2,4] 4 = false := by
  rw [degreeFinish_skip 3 (((theta).insert 2 2 3).insert 2 3 4) 2 [4] 4 (by decide)]
  exact noTheta_3

private theorem thetaOptions_5 :
    candidateChoices (((theta).insert 2 2 3).insert 2 3 5) 4 0 = [] := by rfl

private theorem noTheta_5 :
    degreeFinish 3 (((theta).insert 2 2 3).insert 2 3 5) [4] 0 = false := by
  refine degreeFinish_exhaust 2 (((theta).insert 2 2 3).insert 2 3 5) 4 [] 0 [] (by decide) thetaOptions_5 ?_
  intro p hp
  simp at hp

private theorem noTheta_6 :
    degreeFinish 4 (((theta).insert 2 2 3).insert 2 3 5) [2,4] 4 = false := by
  rw [degreeFinish_skip 3 (((theta).insert 2 2 3).insert 2 3 5) 2 [4] 4 (by decide)]
  exact noTheta_5

private theorem thetaOptions_7 :
    candidateChoices ((theta).insert 2 2 3) 2 3 = [(3,4),(3,5)] := by rfl

private theorem noTheta_7 :
    degreeFinish 5 ((theta).insert 2 2 3) [2,4] 3 = false := by
  refine degreeFinish_exhaust 4 ((theta).insert 2 2 3) 2 [4] 3 [(3,4),(3,5)] (by decide) thetaOptions_7 ?_
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact noTheta_4
  · exact noTheta_6

private theorem thetaOptions_8 :
    candidateChoices ((((theta).insert 2 2 4).insert 2 3 3).insert 4 3 6) 4 4 = [] := by rfl

private theorem noTheta_8 :
    degreeFinish 2 ((((theta).insert 2 2 4).insert 2 3 3).insert 4 3 6) [4] 4 = false := by
  refine degreeFinish_exhaust 1 ((((theta).insert 2 2 4).insert 2 3 3).insert 4 3 6) 4 [] 4 [] (by decide) thetaOptions_8 ?_
  intro p hp
  simp at hp

private theorem thetaOptions_9 :
    candidateChoices ((((theta).insert 2 2 4).insert 2 3 3).insert 4 4 6) 4 5 = [] := by rfl

private theorem noTheta_9 :
    degreeFinish 2 ((((theta).insert 2 2 4).insert 2 3 3).insert 4 4 6) [4] 5 = false := by
  refine degreeFinish_exhaust 1 ((((theta).insert 2 2 4).insert 2 3 3).insert 4 4 6) 4 [] 5 [] (by decide) thetaOptions_9 ?_
  intro p hp
  simp at hp

private theorem thetaOptions_10 :
    candidateChoices (((theta).insert 2 2 4).insert 2 3 3) 4 0 = [(3,6),(4,6)] := by rfl

private theorem noTheta_10 :
    degreeFinish 3 (((theta).insert 2 2 4).insert 2 3 3) [4] 0 = false := by
  refine degreeFinish_exhaust 2 (((theta).insert 2 2 4).insert 2 3 3) 4 [] 0 [(3,6),(4,6)] (by decide) thetaOptions_10 ?_
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact noTheta_8
  · exact noTheta_9

private theorem noTheta_11 :
    degreeFinish 4 (((theta).insert 2 2 4).insert 2 3 3) [2,4] 4 = false := by
  rw [degreeFinish_skip 3 (((theta).insert 2 2 4).insert 2 3 3) 2 [4] 4 (by decide)]
  exact noTheta_10

private theorem thetaOptions_12 :
    candidateChoices (((theta).insert 2 2 4).insert 2 3 5) 4 0 = [] := by rfl

private theorem noTheta_12 :
    degreeFinish 3 (((theta).insert 2 2 4).insert 2 3 5) [4] 0 = false := by
  refine degreeFinish_exhaust 2 (((theta).insert 2 2 4).insert 2 3 5) 4 [] 0 [] (by decide) thetaOptions_12 ?_
  intro p hp
  simp at hp

private theorem noTheta_13 :
    degreeFinish 4 (((theta).insert 2 2 4).insert 2 3 5) [2,4] 4 = false := by
  rw [degreeFinish_skip 3 (((theta).insert 2 2 4).insert 2 3 5) 2 [4] 4 (by decide)]
  exact noTheta_12

private theorem thetaOptions_14 :
    candidateChoices ((theta).insert 2 2 4) 2 3 = [(3,3),(3,5)] := by rfl

private theorem noTheta_14 :
    degreeFinish 5 ((theta).insert 2 2 4) [2,4] 3 = false := by
  refine degreeFinish_exhaust 4 ((theta).insert 2 2 4) 2 [4] 3 [(3,3),(3,5)] (by decide) thetaOptions_14 ?_
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact noTheta_11
  · exact noTheta_13

private theorem thetaOptions_15 :
    candidateChoices ((((theta).insert 2 2 5).insert 2 3 3).insert 4 1 6) 4 2 = [] := by rfl

private theorem noTheta_15 :
    degreeFinish 2 ((((theta).insert 2 2 5).insert 2 3 3).insert 4 1 6) [4] 2 = false := by
  refine degreeFinish_exhaust 1 ((((theta).insert 2 2 5).insert 2 3 3).insert 4 1 6) 4 [] 2 [] (by decide) thetaOptions_15 ?_
  intro p hp
  simp at hp

private theorem thetaOptions_16 :
    candidateChoices (((theta).insert 2 2 5).insert 2 3 3) 4 0 = [(1,6)] := by rfl

private theorem noTheta_16 :
    degreeFinish 3 (((theta).insert 2 2 5).insert 2 3 3) [4] 0 = false := by
  refine degreeFinish_exhaust 2 (((theta).insert 2 2 5).insert 2 3 3) 4 [] 0 [(1,6)] (by decide) thetaOptions_16 ?_
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  subst p
  exact noTheta_15

private theorem noTheta_17 :
    degreeFinish 4 (((theta).insert 2 2 5).insert 2 3 3) [2,4] 4 = false := by
  rw [degreeFinish_skip 3 (((theta).insert 2 2 5).insert 2 3 3) 2 [4] 4 (by decide)]
  exact noTheta_16

private theorem thetaOptions_18 :
    candidateChoices ((((theta).insert 2 2 5).insert 2 3 4).insert 4 1 6) 4 2 = [] := by rfl

private theorem noTheta_18 :
    degreeFinish 2 ((((theta).insert 2 2 5).insert 2 3 4).insert 4 1 6) [4] 2 = false := by
  refine degreeFinish_exhaust 1 ((((theta).insert 2 2 5).insert 2 3 4).insert 4 1 6) 4 [] 2 [] (by decide) thetaOptions_18 ?_
  intro p hp
  simp at hp

private theorem thetaOptions_19 :
    candidateChoices (((theta).insert 2 2 5).insert 2 3 4) 4 0 = [(1,6)] := by rfl

private theorem noTheta_19 :
    degreeFinish 3 (((theta).insert 2 2 5).insert 2 3 4) [4] 0 = false := by
  refine degreeFinish_exhaust 2 (((theta).insert 2 2 5).insert 2 3 4) 4 [] 0 [(1,6)] (by decide) thetaOptions_19 ?_
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  subst p
  exact noTheta_18

private theorem noTheta_20 :
    degreeFinish 4 (((theta).insert 2 2 5).insert 2 3 4) [2,4] 4 = false := by
  rw [degreeFinish_skip 3 (((theta).insert 2 2 5).insert 2 3 4) 2 [4] 4 (by decide)]
  exact noTheta_19

private theorem thetaOptions_21 :
    candidateChoices ((theta).insert 2 2 5) 2 3 = [(3,3),(3,4)] := by rfl

private theorem noTheta_21 :
    degreeFinish 5 ((theta).insert 2 2 5) [2,4] 3 = false := by
  refine degreeFinish_exhaust 4 ((theta).insert 2 2 5) 2 [4] 3 [(3,3),(3,4)] (by decide) thetaOptions_21 ?_
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact noTheta_17
  · exact noTheta_20

private theorem thetaOptions_22 :
    candidateChoices ((((theta).insert 2 3 3).insert 2 4 4).insert 4 1 6) 4 2 = [] := by rfl

private theorem noTheta_22 :
    degreeFinish 2 ((((theta).insert 2 3 3).insert 2 4 4).insert 4 1 6) [4] 2 = false := by
  refine degreeFinish_exhaust 1 ((((theta).insert 2 3 3).insert 2 4 4).insert 4 1 6) 4 [] 2 [] (by decide) thetaOptions_22 ?_
  intro p hp
  simp at hp

private theorem thetaOptions_23 :
    candidateChoices ((((theta).insert 2 3 3).insert 2 4 4).insert 4 3 6) 4 4 = [] := by rfl

private theorem noTheta_23 :
    degreeFinish 2 ((((theta).insert 2 3 3).insert 2 4 4).insert 4 3 6) [4] 4 = false := by
  refine degreeFinish_exhaust 1 ((((theta).insert 2 3 3).insert 2 4 4).insert 4 3 6) 4 [] 4 [] (by decide) thetaOptions_23 ?_
  intro p hp
  simp at hp

private theorem thetaOptions_24 :
    candidateChoices ((((theta).insert 2 3 3).insert 2 4 4).insert 4 4 6) 4 5 = [] := by rfl

private theorem noTheta_24 :
    degreeFinish 2 ((((theta).insert 2 3 3).insert 2 4 4).insert 4 4 6) [4] 5 = false := by
  refine degreeFinish_exhaust 1 ((((theta).insert 2 3 3).insert 2 4 4).insert 4 4 6) 4 [] 5 [] (by decide) thetaOptions_24 ?_
  intro p hp
  simp at hp

private theorem thetaOptions_25 :
    candidateChoices ((((theta).insert 2 3 3).insert 2 4 4).insert 4 5 6) 4 6 = [] := by rfl

private theorem noTheta_25 :
    degreeFinish 2 ((((theta).insert 2 3 3).insert 2 4 4).insert 4 5 6) [4] 6 = false := by
  refine degreeFinish_exhaust 1 ((((theta).insert 2 3 3).insert 2 4 4).insert 4 5 6) 4 [] 6 [] (by decide) thetaOptions_25 ?_
  intro p hp
  simp at hp

private theorem thetaOptions_26 :
    candidateChoices (((theta).insert 2 3 3).insert 2 4 4) 4 0 = [(1,6),(3,6),(4,6),(5,6)] := by rfl

private theorem noTheta_26 :
    degreeFinish 3 (((theta).insert 2 3 3).insert 2 4 4) [4] 0 = false := by
  refine degreeFinish_exhaust 2 (((theta).insert 2 3 3).insert 2 4 4) 4 [] 0 [(1,6),(3,6),(4,6),(5,6)] (by decide) thetaOptions_26 ?_
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact noTheta_22
  · exact noTheta_23
  · exact noTheta_24
  · exact noTheta_25

private theorem noTheta_27 :
    degreeFinish 4 (((theta).insert 2 3 3).insert 2 4 4) [2,4] 5 = false := by
  rw [degreeFinish_skip 3 (((theta).insert 2 3 3).insert 2 4 4) 2 [4] 5 (by decide)]
  exact noTheta_26

private theorem thetaOptions_28 :
    candidateChoices (((theta).insert 2 3 3).insert 2 4 5) 4 0 = [] := by rfl

private theorem noTheta_28 :
    degreeFinish 3 (((theta).insert 2 3 3).insert 2 4 5) [4] 0 = false := by
  refine degreeFinish_exhaust 2 (((theta).insert 2 3 3).insert 2 4 5) 4 [] 0 [] (by decide) thetaOptions_28 ?_
  intro p hp
  simp at hp

private theorem noTheta_29 :
    degreeFinish 4 (((theta).insert 2 3 3).insert 2 4 5) [2,4] 5 = false := by
  rw [degreeFinish_skip 3 (((theta).insert 2 3 3).insert 2 4 5) 2 [4] 5 (by decide)]
  exact noTheta_28

private theorem thetaOptions_30 :
    candidateChoices ((theta).insert 2 3 3) 2 4 = [(4,4),(4,5)] := by rfl

private theorem noTheta_30 :
    degreeFinish 5 ((theta).insert 2 3 3) [2,4] 4 = false := by
  refine degreeFinish_exhaust 4 ((theta).insert 2 3 3) 2 [4] 4 [(4,4),(4,5)] (by decide) thetaOptions_30 ?_
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact noTheta_27
  · exact noTheta_29

private theorem thetaOptions_31 :
    candidateChoices ((((theta).insert 2 3 4).insert 2 4 3).insert 4 1 6) 4 2 = [] := by rfl

private theorem noTheta_31 :
    degreeFinish 2 ((((theta).insert 2 3 4).insert 2 4 3).insert 4 1 6) [4] 2 = false := by
  refine degreeFinish_exhaust 1 ((((theta).insert 2 3 4).insert 2 4 3).insert 4 1 6) 4 [] 2 [] (by decide) thetaOptions_31 ?_
  intro p hp
  simp at hp

private theorem thetaOptions_32 :
    candidateChoices ((((theta).insert 2 3 4).insert 2 4 3).insert 4 3 6) 4 4 = [] := by rfl

private theorem noTheta_32 :
    degreeFinish 2 ((((theta).insert 2 3 4).insert 2 4 3).insert 4 3 6) [4] 4 = false := by
  refine degreeFinish_exhaust 1 ((((theta).insert 2 3 4).insert 2 4 3).insert 4 3 6) 4 [] 4 [] (by decide) thetaOptions_32 ?_
  intro p hp
  simp at hp

private theorem thetaOptions_33 :
    candidateChoices ((((theta).insert 2 3 4).insert 2 4 3).insert 4 4 6) 4 5 = [] := by rfl

private theorem noTheta_33 :
    degreeFinish 2 ((((theta).insert 2 3 4).insert 2 4 3).insert 4 4 6) [4] 5 = false := by
  refine degreeFinish_exhaust 1 ((((theta).insert 2 3 4).insert 2 4 3).insert 4 4 6) 4 [] 5 [] (by decide) thetaOptions_33 ?_
  intro p hp
  simp at hp

private theorem thetaOptions_34 :
    candidateChoices ((((theta).insert 2 3 4).insert 2 4 3).insert 4 5 6) 4 6 = [] := by rfl

private theorem noTheta_34 :
    degreeFinish 2 ((((theta).insert 2 3 4).insert 2 4 3).insert 4 5 6) [4] 6 = false := by
  refine degreeFinish_exhaust 1 ((((theta).insert 2 3 4).insert 2 4 3).insert 4 5 6) 4 [] 6 [] (by decide) thetaOptions_34 ?_
  intro p hp
  simp at hp

private theorem thetaOptions_35 :
    candidateChoices (((theta).insert 2 3 4).insert 2 4 3) 4 0 = [(1,6),(3,6),(4,6),(5,6)] := by rfl

private theorem noTheta_35 :
    degreeFinish 3 (((theta).insert 2 3 4).insert 2 4 3) [4] 0 = false := by
  refine degreeFinish_exhaust 2 (((theta).insert 2 3 4).insert 2 4 3) 4 [] 0 [(1,6),(3,6),(4,6),(5,6)] (by decide) thetaOptions_35 ?_
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact noTheta_31
  · exact noTheta_32
  · exact noTheta_33
  · exact noTheta_34

private theorem noTheta_36 :
    degreeFinish 4 (((theta).insert 2 3 4).insert 2 4 3) [2,4] 5 = false := by
  rw [degreeFinish_skip 3 (((theta).insert 2 3 4).insert 2 4 3) 2 [4] 5 (by decide)]
  exact noTheta_35

private theorem thetaOptions_37 :
    candidateChoices (((theta).insert 2 3 4).insert 2 4 5) 4 0 = [] := by rfl

private theorem noTheta_37 :
    degreeFinish 3 (((theta).insert 2 3 4).insert 2 4 5) [4] 0 = false := by
  refine degreeFinish_exhaust 2 (((theta).insert 2 3 4).insert 2 4 5) 4 [] 0 [] (by decide) thetaOptions_37 ?_
  intro p hp
  simp at hp

private theorem noTheta_38 :
    degreeFinish 4 (((theta).insert 2 3 4).insert 2 4 5) [2,4] 5 = false := by
  rw [degreeFinish_skip 3 (((theta).insert 2 3 4).insert 2 4 5) 2 [4] 5 (by decide)]
  exact noTheta_37

private theorem thetaOptions_39 :
    candidateChoices ((theta).insert 2 3 4) 2 4 = [(4,3),(4,5)] := by rfl

private theorem noTheta_39 :
    degreeFinish 5 ((theta).insert 2 3 4) [2,4] 4 = false := by
  refine degreeFinish_exhaust 4 ((theta).insert 2 3 4) 2 [4] 4 [(4,3),(4,5)] (by decide) thetaOptions_39 ?_
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact noTheta_36
  · exact noTheta_38

private theorem thetaOptions_40 :
    candidateChoices (((theta).insert 2 3 5).insert 2 4 3) 4 0 = [] := by rfl

private theorem noTheta_40 :
    degreeFinish 3 (((theta).insert 2 3 5).insert 2 4 3) [4] 0 = false := by
  refine degreeFinish_exhaust 2 (((theta).insert 2 3 5).insert 2 4 3) 4 [] 0 [] (by decide) thetaOptions_40 ?_
  intro p hp
  simp at hp

private theorem noTheta_41 :
    degreeFinish 4 (((theta).insert 2 3 5).insert 2 4 3) [2,4] 5 = false := by
  rw [degreeFinish_skip 3 (((theta).insert 2 3 5).insert 2 4 3) 2 [4] 5 (by decide)]
  exact noTheta_40

private theorem thetaOptions_42 :
    candidateChoices (((theta).insert 2 3 5).insert 2 4 4) 4 0 = [] := by rfl

private theorem noTheta_42 :
    degreeFinish 3 (((theta).insert 2 3 5).insert 2 4 4) [4] 0 = false := by
  refine degreeFinish_exhaust 2 (((theta).insert 2 3 5).insert 2 4 4) 4 [] 0 [] (by decide) thetaOptions_42 ?_
  intro p hp
  simp at hp

private theorem noTheta_43 :
    degreeFinish 4 (((theta).insert 2 3 5).insert 2 4 4) [2,4] 5 = false := by
  rw [degreeFinish_skip 3 (((theta).insert 2 3 5).insert 2 4 4) 2 [4] 5 (by decide)]
  exact noTheta_42

private theorem thetaOptions_44 :
    candidateChoices ((theta).insert 2 3 5) 2 4 = [(4,3),(4,4)] := by rfl

private theorem noTheta_44 :
    degreeFinish 5 ((theta).insert 2 3 5) [2,4] 4 = false := by
  refine degreeFinish_exhaust 4 ((theta).insert 2 3 5) 2 [4] 4 [(4,3),(4,4)] (by decide) thetaOptions_44 ?_
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact noTheta_41
  · exact noTheta_43

private theorem thetaOptions_45 :
    candidateChoices (theta) 2 0 = [(2,3),(2,4),(2,5),(3,3),(3,4),(3,5)] := by rfl

private theorem noTheta_45 :
    degreeFinish 6 (theta) [2,4] 0 = false := by
  refine degreeFinish_exhaust 5 (theta) 2 [4] 0 [(2,3),(2,4),(2,5),(3,3),(3,4),(3,5)] (by decide) thetaOptions_45 ?_
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact noTheta_7
  · exact noTheta_14
  · exact noTheta_21
  · exact noTheta_30
  · exact noTheta_39
  · exact noTheta_44

/-- Stronger local check: the two rim vertices already cannot both attain degree four. -/
theorem theta_two_targets_checked : degreeFinish 6 theta [2,4] 0 = false := noTheta_45

end RainbowSix.Check