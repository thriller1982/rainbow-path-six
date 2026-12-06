import RainbowSix.Realization
import RainbowSix.Palette

namespace RainbowSix
namespace Cert

open Check

def sevenActualRoute {V : Type} (w u a b c d z : V) (rev : Bool) : List V :=
  if rev then [z,a,d,c,b,a,u,w] else [w,u,a,b,c,d,a,z]

def sevenRootColors {V : Type} (G : Graph V) (w u a b c d z : V) (rev : Bool) (i : Nat) :
    Nat := (G.pathColors (sevenActualRoute w u a b c d z rev))[i]!

theorem decode_sevenRoute {n : Nat} {a b c d u w z : Vertex n} {axes : List (Fin n)}
    {mask : Nat} (N : NormalizedSeven a b c d u w z axes mask) (rev : Bool) :
    (sevenRoute mask rev).map (decode a axes) = sevenActualRoute w u a b c d z rev := by
  cases rev <;>
    simp [sevenRoute,sevenActualRoute,N.decode_w,N.decode_u,N.decode_a,N.decode_b,
      N.decode_c,N.decode_d,N.decode_z]

theorem seven_walk_colors {V : Type} {G : Graph V} {a b c d u w z : V}
    (S : G.SevenSupport a b c d u w z) (rev : Bool) :
    G.walk (sevenActualRoute w u a b c d z rev) ∧
    (G.pathColors (sevenActualRoute w u a b c d z rev)).Nodup := by
  have H := S.cols
  cases rev
  · refine ⟨⟨G.flip S.uw,G.flip S.au,S.ab,S.bc,S.cd,S.da,S.az,trivial⟩,?_⟩
    simp only [sevenActualRoute,if_false,Graph.pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      or_false,not_or,G.color_symm w u,G.color_symm u a]
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at H
    simp_all [ne_comm]
  · refine ⟨⟨G.flip S.az,G.flip S.da,G.flip S.cd,G.flip S.bc,G.flip S.ab,S.au,S.uw,trivial⟩,?_⟩
    simp only [sevenActualRoute,if_true,Graph.pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,
      or_false,not_or,G.color_symm z a,G.color_symm a d,G.color_symm d c,G.color_symm c b,G.color_symm b a]
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at H
    simp_all [ne_comm]

private theorem nodup_get_injective {V : Type} {l : List V} (nd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (he : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a xs ih =>
    obtain ⟨ha,hxs⟩ := List.nodup_cons.mp nd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        have hj' : j < xs.length := by simpa using hj
        have mem : xs[j] ∈ xs := List.getElem_mem hj'
        change a = xs[j] at he
        exact (ha (he.symm ▸ mem)).elim
    | succ i =>
      cases j with
      | zero =>
        have hi' : i < xs.length := by simpa using hi
        have mem : xs[i] ∈ xs := List.getElem_mem hi'
        change xs[i] = a at he
        exact (ha (he ▸ mem)).elim
      | succ j =>
        simp only [List.getElem_cons_succ] at he
        simp only [List.length_cons] at hi hj
        exact congrArg Nat.succ (ih hxs (by omega) (by omega) he)

private theorem fromRoute_real {V : Type} (G : Graph V) (f : Nat → V) (col : Nat → Nat)
    (r : List Nat) (k : Nat) (hw : G.walk (r.map f))
    (hcol : ∀ i < (G.pathColors (r.map f)).length, col (k+i) = (G.pathColors (r.map f))[i]!) :
    ∀ e ∈ fromRoute k r, RealEdge G f col e := by
  induction r generalizing k with
  | nil => simp [fromRoute]
  | cons p r ih =>
    cases r with
    | nil => simp [fromRoute]
    | cons q r =>
      intro e he
      simp only [fromRoute,List.mem_cons] at he
      change G.adj (f p) (f q) = true ∧ G.walk ((q::r).map f) at hw
      rcases he with rfl | he
      · refine ⟨hw.1,?_⟩
        symm
        have h := hcol 0 (by simp [Graph.pathColors])
        simpa [Graph.pathColors] using h
      · apply ih (k+1) hw.2 _ e he
        intro j hj
        have ht := hcol (j+1) (by simpa [Graph.pathColors] using hj)
        simpa [Graph.pathColors,Nat.add_assoc,Nat.add_comm 1 j] using ht

theorem realize_normalized_seven {n : Nat} {G : Graph (Vertex n)} {a b c d u w z : Vertex n}
    {axes : List (Fin n)} {mask : Nat}
    (S : G.SevenSupport a b c d u w z) (N : NormalizedSeven a b c d u w z axes mask)
    (rev : Bool) :
    Realization G a (seven mask rev) axes (sevenRootColors G w u a b c d z rev) := by
  have D := decode_sevenRoute N rev
  obtain ⟨hw,hc⟩ := seven_walk_colors S rev
  have len : (G.pathColors (sevenActualRoute w u a b c d z rev)).length = 7 := by
    cases rev <;> rfl
  have ax : axes.length = (seven mask rev).axes := by simpa [seven,beq_iff_eq] using N.axis_count
  refine ⟨ax,N.nodup,?_,?_,?_⟩
  · intro i j hi hj eq
    have hi' : i < (G.pathColors (sevenActualRoute w u a b c d z rev)).length := by simpa [seven,len] using hi
    have hj' : j < (G.pathColors (sevenActualRoute w u a b c d z rev)).length := by simpa [seven,len] using hj
    unfold sevenRootColors at eq
    rw [getElem!_pos (G.pathColors (sevenActualRoute w u a b c d z rev)) i hi',
        getElem!_pos (G.pathColors (sevenActualRoute w u a b c d z rev)) j hj'] at eq
    exact nodup_get_injective hc hi' hj' eq
  · intro e he
    have casesMask := N.mask_cases
    simp only [List.mem_cons,List.not_mem_nil,or_false] at casesMask
    rcases casesMask with rfl|rfl|rfl|rfl <;> cases rev <;>
      simp only [seven,sevenRoute,fromRoute,List.reverse_cons,List.reverse_nil,List.cons_append,
        List.append_nil,List.mem_cons,List.not_mem_nil,or_false,if_true,if_false] at he <;>
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · apply fromRoute_real G (decode a axes) _
    · rwa [D]
    · intro i hi
      simp [D,sevenRootColors]

theorem seven_actual_star {V : Type} {G : Graph V} {a b c d u w z : V} {side : V → Bool}
    (bi : G.Bipartite side) (k23 : G.K23Free) (proper : G.Proper)
    (noSix : ¬ G.HasSix) (hd : ∀ v ∈ G.vertices, 4 ≤ G.deg v)
    (S : G.SevenSupport a b c d u w z) (rev : Bool) :
    ∀ i ∈ starColors rev, ∃ v, G.adj w v = true ∧ G.color w v = sevenRootColors G w u a b c d z rev i := by
  intro i hi
  have mem : sevenRootColors G w u a b c d z rev i ∈
      [G.color a u,G.color u w,G.color b c,G.color c d] := by
    cases rev
    · change i ∈ [1,3,4] at hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl <;> simp [sevenRootColors,sevenActualRoute,Graph.pathColors,G.color_symm u a]
    · change i ∈ [2,3,5] at hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl <;> simp [sevenRootColors,sevenActualRoute,Graph.pathColors,
        G.color_symm d c,G.color_symm c b]
  obtain ⟨v,hv,he⟩ := List.mem_map.mp ((G.seven_tail_four_core_palette bi k23 proper noSix hd S _).mpr mem)
  exact ⟨v,G.mem_neighbors.mp hv,he⟩

theorem sevenActualRoute_length {V : Type} (w u a b c d z : V) (rev : Bool) :
    (sevenActualRoute w u a b c d z rev).length = 8 := by cases rev <;> rfl

theorem sevenActualColors_length {V : Type} (G : Graph V) (w u a b c d z : V) (rev : Bool) :
    (G.pathColors (sevenActualRoute w u a b c d z rev)).length = 7 := by cases rev <;> rfl

private theorem pairwise_getElem_rel {α : Type} {R : α → α → Prop} {l : List α}
    (ord : l.Pairwise R) {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (lt : i < j) : R l[i] l[j] := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        have hj' : j < xs.length := by simpa using hj
        have mem : xs[j] ∈ xs := List.getElem_mem hj'
        exact head _ mem
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have hi' : i < xs.length := by simpa using hi
        have hj' : j < xs.length := by simpa using hj
        exact ih tail hi' hj' (by omega)

/-- For an increasing host walk, numeric root labels preserve its strict order. -/
theorem sevenRootColors_strict_iff {V : Type} {G : Graph V} {w u a b c d z : V} {rev : Bool}
    (ord : (G.pathColors (sevenActualRoute w u a b c d z rev)).Pairwise (· < ·))
    {i j : Nat} (hi : i < 7) (hj : j < 7) :
    sevenRootColors G w u a b c d z rev i < sevenRootColors G w u a b c d z rev j ↔ i < j := by
  let L := G.pathColors (sevenActualRoute w u a b c d z rev)
  have hi' : i < L.length := by simpa [L,sevenActualColors_length] using hi
  have hj' : j < L.length := by simpa [L,sevenActualColors_length] using hj
  change L[i]! < L[j]! ↔ i < j
  rw [getElem!_pos L i hi',getElem!_pos L j hj']
  constructor
  · intro h
    rcases Nat.lt_trichotomy i j with h' | h' | h'
    · exact h'
    · subst j
      exact False.elim (Nat.lt_irrefl _ h)
    · exact False.elim (Nat.lt_asymm h (pairwise_getElem_rel ord hj' hi' h'))
  · intro lt
    exact pairwise_getElem_rel ord hi' hj' lt

private theorem route_lookup_map {U V : Type} [Inhabited U] [Inhabited V]
    (f : U → V) (l : List U) {i : Nat} (hi : i < l.length) :
    (l.map f)[i]! = f l[i]! := by
  have hm : i < (l.map f).length := by simpa using hi
  rw [getElem!_pos (l.map f) i hm,getElem!_pos l i hi,List.getElem_map]

private theorem at_named_left {V : Type} [Inhabited V]
    (A B : List V) (x y : V) : (A ++ x :: y :: B)[A.length]! = x := by
  have hl : A.length < (A ++ x :: y :: B).length := by simp
  rw [getElem!_pos (A ++ x :: y :: B) A.length hl,List.getElem_append_right (Nat.le_refl _)]
  simp

private theorem at_named_right {V : Type} [Inhabited V]
    (A B : List V) (x y : V) : (A ++ x :: y :: B)[A.length+1]! = y := by
  have hl : A.length+1 < (A ++ x :: y :: B).length := by
    simp only [List.length_append,List.length_cons]
    omega
  rw [getElem!_pos (A ++ x :: y :: B) (A.length+1) hl,List.getElem_append_right (Nat.le_succ _)]
  have he : A.length+1-A.length = 1 := by omega
  simp [he]

private theorem color_at_named_edge {V : Type} (G : Graph V) (A B : List V) (x y : V) :
    (G.pathColors (A ++ x :: y :: B))[A.length]! = G.color x y := by
  induction A with
  | nil => simp [Graph.pathColors]
  | cons u A ih =>
    cases A with
    | nil => simp [Graph.pathColors]
    | cons v A =>
      change (G.color u v :: G.pathColors ((v :: A) ++ x :: y :: B))[(v :: A).length + 1]! = G.color x y
      simpa using ih

/-- Identify the endpoint masks and label of an edge cut in the root route. -/
theorem decode_seven_cut {n : Nat} (G : Graph (Vertex n)) {a b c d u w z : Vertex n}
    {axes : List (Fin n)} {mask : Nat} (N : NormalizedSeven a b c d u w z axes mask)
    (rev : Bool) {A B : List (Vertex n)} {x y : Vertex n}
    (cut : sevenActualRoute w u a b c d z rev = A ++ x :: y :: B) :
    x = decode a axes ((sevenRoute mask rev)[A.length]!) ∧
    y = decode a axes ((sevenRoute mask rev)[A.length+1]!) ∧
    G.color x y = sevenRootColors G w u a b c d z rev A.length := by
  let route := sevenRoute mask rev
  have D : route.map (decode a axes) = A ++ x :: y :: B := (decode_sevenRoute N rev).trans cut
  have len : route.length = (A ++ x :: y :: B).length := by
    simpa using congrArg List.length D
  have ha : A.length < route.length := by
    rw [len]
    simp
  have hb : A.length+1 < route.length := by
    rw [len]
    simp only [List.length_append,List.length_cons]
    omega
  refine ⟨?_,?_,?_⟩
  · rw [← route_lookup_map (decode a axes) route ha,D,at_named_left]
  · rw [← route_lookup_map (decode a axes) route hb,D,at_named_right]
  · rw [sevenRootColors,cut,color_at_named_edge]

theorem sevenRoute_length (mask : Nat) (rev : Bool) : (sevenRoute mask rev).length = 8 := by
  cases rev <;> rfl

theorem sevenRoute_mask_bound {mask : Nat} (hm : mask ∈ tailEnds) (rev : Bool)
    {i : Nat} (hi : i < (sevenRoute mask rev).length) :
    (sevenRoute mask rev)[i]! < 2 ^ (seven mask rev).axes := by
  rw [getElem!_pos (sevenRoute mask rev) i hi]
  have h := List.getElem_mem hi
  generalize he : (sevenRoute mask rev)[i] = x at *
  simp only [tailEnds,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl <;> cases rev <;>
    simp [sevenRoute] at h <;> simp [seven] <;> omega

end Cert
end RainbowSix
