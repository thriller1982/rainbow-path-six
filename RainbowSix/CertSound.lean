import RainbowSix.Cert

namespace RainbowSix.Cert

open RainbowSix.Check

/-- A guided stretch only examines the edges listed in the certificate. -/
def guided (g : Edges) : List Nat → Nat → List Nat → List Nat →
    (Nat → List Nat → List Nat → Bool) → Bool
  | [], u, vs, cs, done => done u vs cs
  | i::is, u, vs, cs, done =>
    match g[i]? with
    | none => false
    | some e => match e.from u with
      | none => false
      | some (v,c) =>
        !vs.contains v && !cs.contains c && guided g is v (v::vs) (c::cs) done

theorem guided_sound (g : Edges) (is : List Nat) (u : Nat) (vs cs : List Nat)
    (test done : Nat → List Nat → List Nat → Bool)
    (implies : ∀ v w c, test v w c = true → done v w c = true)
    (h : guided g is u vs cs test = true) :
    stretch g is.length u vs cs done = true := by
  induction is generalizing u vs cs with
  | nil => exact implies _ _ _ h
  | cons i is ih =>
    simp only [guided] at h
    cases he : g[i]? with
    | none => rw [he] at h; contradiction
    | some e =>
      rw [he] at h
      cases hd : e.from u with
      | none => simp only [hd] at h; contradiction
      | some v =>
        obtain ⟨v,c⟩ := v
        simp only [hd] at h
        simp only [Bool.and_eq_true] at h
        simp only [List.length_cons,stretch,List.any_eq_true]
        refine ⟨(v,c),?_,?_⟩
        · exact List.mem_filterMap.mpr ⟨e, List.getElem?_mem he, hd⟩
        · simp only [Bool.and_eq_true]
          exact ⟨h.1, ih _ _ _ h.2⟩

/-- Decode n indices (four bits per entry, least significant first). -/
def digits : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, num => (num % 16) :: digits k (num / 16)

@[simp] theorem digits_length (k n : Nat) : (digits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [digits,ih]

/-- Three low bits give the first arm length; the next five nibbles give
edge indices into the existing explored graph. The selected new edge
joins the two arms. -/
def witness (s : State) (u : Nat) (m : Move) (code : Nat) : Bool :=
  let v := vertexOnAxis u m.axis
  let k := code % 8
  let data := code / 8
  k < 6 && guided s.edges (digits k data) u [u,v] [m.color]
    fun _ vs cs => guided s.edges (digits (5-k) (data / (16^k))) v vs cs fun _ _ _ => true

theorem witness_sound (s : State) (u : Nat) (m : Move) (code : Nat)
    (h : witness s u m code = true) :
    through s.edges ⟨u, vertexOnAxis u m.axis, m.color⟩ = true := by
  let v := vertexOnAxis u m.axis
  let k := code % 8
  let data := code / 8
  change (decide (k < 6) &&
    guided s.edges (digits k data) u [u,v] [m.color]
      (fun _ vs cs => guided s.edges (digits (5-k) (data / (16^k))) v vs cs fun _ _ _ => true)) =
      true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hk, h⟩ := h
  simp only [through, List.any_eq_true]
  refine ⟨k,List.mem_range.mpr (of_decide_eq_true hk),?_⟩
  let d1 := fun (_ : Nat) (vs cs : List Nat) =>
    guided s.edges (digits (5-k) (data / (16^k))) v vs cs fun _ _ _ => true
  let d2 := fun (_ : Nat) (vs cs : List Nat) =>
    stretch s.edges (5-k) v vs cs fun _ _ _ => true
  have impl : ∀ a vs cs, d1 a vs cs = true → d2 a vs cs = true := by
    intro _ vs cs hs
    have hh := guided_sound _ _ _ _ _ (fun _ _ _ => true) (fun _ _ _ => true)
      (fun _ _ _ e => e) hs
    simpa [d2] using hh
  have hh := guided_sound _ _ _ _ _ d1 d2 impl h
  simpa [v,d2] using hh

/-- A node lists one reason for each permitted step, in the exact order
returned by moves. A rejected leaf must show an explicit six-edge path. -/
inductive Tree where
  | reject (code : Nat)
  | node (children : List Tree)

def matchAll {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a::as, b::bs => p a b && matchAll p as bs
  | _, _ => false

theorem matchAll_has {α β : Type} {p : α → β → Bool} {as : List α} {bs : List β}
    (h : matchAll p as bs = true) {a : α} (ha : a ∈ as) : ∃ b ∈ bs, p a b = true := by
  induction as generalizing bs with
  | nil => simp at ha
  | cons x xs ih =>
    cases bs with
    | nil => simp [matchAll] at h
    | cons y ys =>
      have hh := h
      simp only [matchAll,Bool.and_eq_true] at hh
      rcases List.mem_cons.mp ha with rfl | hm
      · exact ⟨y,by simp,hh.1⟩
      · obtain ⟨b,hb,hp⟩ := ih hh.2 hm
        exact ⟨b,by simp [hb],hp⟩

def maskOf : List Nat → Nat
  | [] => 0
  | c::cs => 2^c ||| maskOf cs

@[simp] theorem testBit_maskOf (cs : List Nat) (c : Nat) :
    (maskOf cs).testBit c = cs.contains c := by
  induction cs with
  | nil => simp [maskOf]
  | cons a t ih =>
    rw [maskOf,Nat.testBit_or,Nat.testBit_two_pow,ih,List.contains_cons]
    by_cases h : a = c
    · subst a; simp
    · have h' := Ne.symm h
      simp [h,h']

def maskPairs : List (Nat × Nat) → Nat
  | [] => 0
  | p::ps => 2^p.2 ||| maskPairs ps

@[simp] theorem testBit_maskPairs (ps : List (Nat × Nat)) (c : Nat) :
    (maskPairs ps).testBit c = ps.any (fun p => p.2 == c) := by
  induction ps with
  | nil => simp [maskPairs]
  | cons p t ih =>
    rw [maskPairs,Nat.testBit_or,Nat.testBit_two_pow,ih,List.any_cons]
    by_cases h : p.2 = c <;> simp [h]

private theorem any_or {α : Type} (l : List α) (p q : α → Bool) :
    l.any (fun x => p x || q x) = (l.any p || l.any q) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.any_cons,ih]; cases p a <;> cases q a <;> simp

/-- Kernel-oriented version: compute incident palettes once for each endpoint,
then use a single bit lookup per candidate color. -/
def fastMoves (back : Bool) (s : State) (u bound : Nat) (used : List Nat) : List Move :=
  let here := incident s.edges u
  let palette := maskOf used ||| maskPairs here
  (List.range (s.axes+1)).flatMap fun d =>
    let v := vertexOnAxis u d
    match here.findSome? (fun p => if p.1 == v then some p.2 else none) with
    | some c => if eligible back bound used c then [Move.mk d c false] else []
    | none =>
      let to := incident s.edges v
      let banned := palette ||| maskPairs to
      let edgePresent := here.any (fun p => p.1 == v)
      ((List.range (s.colors+1)).filter fun c =>
        !edgePresent && !banned.testBit c && timeOK back bound c).map
        fun c => Move.mk d c true

theorem fastMoves_eq (back : Bool) (s : State) (u bound : Nat) (cs : List Nat) :
    fastMoves back s u bound cs = moves back s u bound cs := by
  dsimp only [fastMoves,moves]
  apply congrArg ((List.range (s.axes+1)).flatMap)
  funext d
  let v := vertexOnAxis u d
  let L := incident s.edges u
  let R := incident s.edges v
  change (match L.findSome? (fun p => if p.1 == v then some p.2 else none) with
    | some c => if eligible back bound cs c then [Move.mk d c false] else []
    | none => ((List.range (s.colors+1)).filter fun c =>
        !(L.any (fun p => p.1 == v)) &&
        !((maskOf cs ||| maskPairs L) ||| maskPairs R).testBit c &&
        timeOK back bound c).map fun c => Move.mk d c true) =
      (match L.findSome? (fun p => if p.1 == v then some p.2 else none) with
        | some c => if eligible back bound cs c then [Move.mk d c false] else []
        | none => ((List.range (s.colors+1)).filter fun c =>
            eligible back bound cs c && fresh s.edges u v c).map fun c => Move.mk d c true)
  cases L.findSome? (fun p => if p.1 == v then some p.2 else none)
  · apply congrArg (fun l : List Nat => l.map (fun c => Move.mk d c true))
    apply congrArg (fun fn : Nat → Bool => (List.range (s.colors+1)).filter fn)
    funext c
    have hh := any_or L (fun p => p.1 == v) (fun p => p.2 == c)
    simp only [eligible,fresh, ← show L = incident s.edges u from rfl,
      ← show R = incident s.edges v from rfl,Nat.testBit_or,testBit_maskOf,testBit_maskPairs,hh]
    cases L.any (fun p => p.1 == v) <;> cases L.any (fun p => p.2 == c) <;>
      cases R.any (fun p => p.2 == c) <;> cases cs.contains c <;> cases timeOK back bound c <;> rfl
  · rfl
def verify : List Bool → State → Nat → Nat → Nat → Nat → List Nat → Tree → Bool
  | [], _, _, _, _, _, _, _ => false
  | side :: pl, s, x, b, y, f, cs, Tree.node ts =>
    let u := if side then x else y
    let B := if side then b else f
    matchAll (fun m t =>
      match t with
      | Tree.reject code => m.newEdge && witness s u m code
      | Tree.node ds =>
        let t := moveState s u m
        let v := vertexOnAxis u m.axis
        let o := moveBound B m
        let used := m.color::cs
        if side then verify pl t v o y f used (Tree.node ds)
        else verify pl t x b v o used (Tree.node ds))
      (fastMoves side s u B cs) ts
  | _::_, _, _, _, _, _, _, Tree.reject _ => false

theorem step_failure (back : Bool) (s : State) (u B : Nat) (cs : List Nat)
    (done : State → Nat → Nat → List Nat → Bool)
    (h : ∀ m ∈ moves back s u B cs, feasible s u m = true →
      done (moveState s u m) (vertexOnAxis u m.axis) (moveBound B m) (m.color::cs) = false) :
    step back s u B cs done = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨m,hm,ht⟩ := List.any_eq_true.mp he
  simp only [Bool.and_eq_true] at ht
  have ⟨hf,hd⟩ := ht
  rw [h _ hm hf] at hd
  contradiction

theorem false_feasible_of_reject (s : State) (u : Nat) (m : Move) (code : Nat)
    (hn : m.newEdge = true) (hw : witness s u m code = true) :
    feasible s u m = false := by
  simp [feasible, hn, witness_sound _ _ _ _ hw]

theorem verify_sound (pl : List Bool) (s : State) (x b y f : Nat) (cs : List Nat) (t : Tree)
    (h : verify pl s x b y f cs t = true) : finish pl s x b y f cs = false := by
  induction pl generalizing s x b y f cs t with
  | nil => contradiction
  | cons side pl ih =>
    cases t with
    | reject => cases side <;> contradiction
    | node ts =>
      cases side
      · apply step_failure false s y f cs
        intro m hm hf
        have hm' : m ∈ fastMoves false s y f cs := by rwa [fastMoves_eq]
        obtain ⟨a,_,ha⟩ := matchAll_has h hm'
        cases a with
        | reject code =>
          simp only [Bool.and_eq_true] at ha
          have ⟨hn,hw⟩ := ha
          rw [false_feasible_of_reject s y m code hn hw] at hf
          contradiction
        | node ds => exact ih _ _ _ _ _ _ _ ha
      · apply step_failure true s x b cs
        intro m hm hf
        have hm' : m ∈ fastMoves true s x b cs := by rwa [fastMoves_eq]
        obtain ⟨a,_,ha⟩ := matchAll_has h hm'
        cases a with
        | reject code =>
          simp only [Bool.and_eq_true] at ha
          have ⟨hn,hw⟩ := ha
          rw [false_feasible_of_reject s x m code hn hw] at hf
          contradiction
        | node ds => exact ih _ _ _ _ _ _ _ ha

end RainbowSix.Cert