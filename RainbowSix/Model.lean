/- Adapted from the local rainbow-path-six-lab geometry development. -/
import RainbowSix.Paths

namespace RainbowSix

/-- A subgraph of a Boolean cube given by its available directions.
Colors are arbitrary natural-number labels on its edges. -/
structure Model (n : Nat) where
  active : Vertex n → Prop
  options : Vertex n → List (Fin n)
  options_nodup : ∀ x, (options x).Nodup
  active_step : ∀ {x i}, active x → i ∈ options x → active (flip i x)
  undirected : ∀ x i, i ∈ options x ↔ i ∈ options (flip i x)
  color : Vertex n → Fin n → Nat
  reverse_color : ∀ x i, color (flip i x) i = color x i
  proper : ∀ {x i j}, i ∈ options x → j ∈ options x → color x i = color x j → i = j

namespace Model
variable {n : Nat} (G : Model n)

def degree (x : Vertex n) : Nat := (G.options x).length

def legal : Vertex n → List (Fin n) → Prop
  | _, [] => True
  | x, i::is => i ∈ G.options x ∧ legal (flip i x) is

def colors : Vertex n → List (Fin n) → List Nat
  | _, [] => []
  | x, i::is => G.color x i :: colors (flip i x) is

def RainbowPath (x : Vertex n) (l : List (Fin n)) : Prop :=
  G.active x ∧ G.legal x l ∧ (trace x l).Nodup ∧ (G.colors x l).Nodup

theorem choose_avoiding (x : Vertex n) (D : List (Fin n)) (C : List Nat)
    (lim : D.length + C.length < G.degree x) :
    ∃ i, i ∈ G.options x ∧ i ∉ D ∧ G.color x i ∉ C := by
  classical
  apply Classical.byContradiction
  intro no
  let key (i : Fin n) : Sum (Fin n) Nat :=
    if i ∈ D then Sum.inl i else Sum.inr (G.color x i)
  have hn : ((G.options x).map key).Nodup := by
    change ((G.options x).map key).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    apply (G.options_nodup x).imp_of_mem
    intro i j hi hj hn eq
    by_cases id : i ∈ D <;> by_cases jd : j ∈ D <;> simp [key,id,jd] at eq
    · exact hn eq
    · exact hn (G.proper hi hj eq)
  have out := length_le_of_nodup_contained hn
    (r := D.map Sum.inl ++ C.map Sum.inr) (by
      intro c hc
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
      apply List.mem_append.mpr
      by_cases id : i ∈ D
      · exact Or.inl (List.mem_map.mpr ⟨i,id,by simp [key,id]⟩)
      · have ic : G.color x i ∈ C := by
          apply Classical.byContradiction
          intro h
          exact no ⟨i,hi,id,h⟩
        exact Or.inr (List.mem_map.mpr ⟨G.color x i,ic,by simp [key,id]⟩))
  apply (Nat.not_le_of_lt lim)
  simpa [degree] using out

/-- A color-fresh move cannot immediately retrace the preceding edge. -/
theorem move_ne_last {x : Vertex n} {i j : Fin n}
    (h : G.color (flip i x) j ≠ G.color x i) : i ≠ j := by
  intro eq
  subst j
  exact h (G.reverse_color x i)

/-- In minimum degree four, any specified first edge starts such a rainbow four-path. -/
theorem rooted_four_from_edge (hd : ∀ x, G.active x → 4 ≤ G.degree x)
    {x : Vertex n} (hx : G.active x) {a : Fin n} (ea : a ∈ G.options x) :
    ∃ b c d, G.RainbowPath x [a,b,c,d] ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  let x1 := flip a x
  have hx1 : G.active x1 := G.active_step hx ea
  let A := G.color x a
  obtain ⟨b,eb,hdir1,hcol1⟩ := G.choose_avoiding x1 [] [A] (by
    change 1 < G.degree x1
    have h := hd x1 hx1
    omega)
  let x2 := flip b x1
  have hx2 : G.active x2 := G.active_step hx1 eb
  let B := G.color x1 b
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hcol1
  have ab := G.move_ne_last (x := x) (i := a) (j := b) hcol1
  obtain ⟨c,ec,hdir2,hcol2⟩ := G.choose_avoiding x2 [a] [A,B] (by
    change 3 < G.degree x2
    have h := hd x2 hx2
    omega)
  let x3 := flip c x2
  have hx3 : G.active x3 := G.active_step hx2 ec
  let C := G.color x2 c
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hcol2 hdir2
  have bc := G.move_ne_last (x := x1) (i := b) (j := c) hcol2.2
  have ac := Ne.symm hdir2
  obtain ⟨d,ed,hdir3,hcol3⟩ := G.choose_avoiding x3 [] [A,B,C] (by
    change 3 < G.degree x3
    have h := hd x3 hx3
    omega)
  let D := G.color x3 d
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hcol3
  have cd := G.move_ne_last (x := x2) (i := c) (j := d) hcol3.2.2
  refine ⟨b,c,d,⟨⟨hx,⟨ea,eb,ec,ed,trivial⟩,four_trace_simple x ab ac bc cd,?_⟩,ab,ac,bc⟩⟩
  change [A,B,C,D].Nodup
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,not_false_eq_true,and_true]
  exact ⟨⟨Ne.symm hcol1,Ne.symm hcol2.1,Ne.symm hcol3.1⟩,⟨Ne.symm hcol2.2,Ne.symm hcol3.2.1⟩,Ne.symm hcol3.2.2⟩

/-- An independent minimum-degree-six result, with an arbitrary prescribed starting vertex. -/
theorem rooted_six (hd : ∀ x, G.active x → 6 ≤ G.degree x)
    {x : Vertex n} (hx : G.active x) :
    ∃ a b c d e f, G.RainbowPath x [a,b,c,d,e,f] := by
  obtain ⟨a,ea,hdir0,hcol0⟩ := G.choose_avoiding x [] [] (by
    change 0 < G.degree x
    have h := hd x hx
    omega)
  let x1 := flip a x
  have hx1 : G.active x1 := G.active_step hx ea
  let A := G.color x a
  obtain ⟨b,eb,hdir1,hcol1⟩ := G.choose_avoiding x1 [] [A] (by
    change 1 < G.degree x1
    have h := hd x1 hx1
    omega)
  let x2 := flip b x1
  have hx2 : G.active x2 := G.active_step hx1 eb
  let B := G.color x1 b
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hcol1
  have ab := G.move_ne_last (x := x) (i := a) (j := b) hcol1
  obtain ⟨c,ec,hdir2,hcol2⟩ := G.choose_avoiding x2 [a] [A,B] (by
    change 3 < G.degree x2
    have h := hd x2 hx2
    omega)
  let x3 := flip c x2
  have hx3 : G.active x3 := G.active_step hx2 ec
  let C := G.color x2 c
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hcol2 hdir2
  have bc := G.move_ne_last (x := x1) (i := b) (j := c) hcol2.2
  have ac := Ne.symm hdir2
  obtain ⟨d,ed,hdir3,hcol3⟩ := G.choose_avoiding x3 [a,b] [A,B,C] (by
    change 5 < G.degree x3
    have h := hd x3 hx3
    omega)
  let x4 := flip d x3
  have hx4 : G.active x4 := G.active_step hx3 ed
  let D := G.color x3 d
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hcol3 hdir3
  have cd := G.move_ne_last (x := x2) (i := c) (j := d) hcol3.2.2
  have ad := Ne.symm hdir3.1
  have bd := Ne.symm hdir3.2
  obtain ⟨e,ee,hdir4,hcol4⟩ := G.choose_avoiding x4 [c] [A,B,C,D] (by
    change 5 < G.degree x4
    have h := hd x4 hx4
    omega)
  let x5 := flip e x4
  have hx5 : G.active x5 := G.active_step hx4 ee
  let E := G.color x4 e
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hcol4 hdir4
  have de := G.move_ne_last (x := x3) (i := d) (j := e) hcol4.2.2.2
  have ce := Ne.symm hdir4
  obtain ⟨f,ef,hdir5,hcol5⟩ := G.choose_avoiding x5 [] [A,B,C,D,E] (by
    change 5 < G.degree x5
    have h := hd x5 hx5
    omega)
  let F := G.color x5 f
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hcol5
  have efDistinct : e ≠ f := G.move_ne_last (x := x4) (i := e) (j := f) hcol5.2.2.2.2
  refine ⟨a,b,c,d,e,f, ⟨hx,⟨ea,eb,ec,ed,ee,ef,trivial⟩,six_trace_simple x ab ac ad bc bd cd ce de efDistinct,?_⟩⟩
  change [A,B,C,D,E,F].Nodup
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,not_false_eq_true,and_true]
  exact ⟨⟨Ne.symm hcol1,Ne.symm hcol2.1,Ne.symm hcol3.1,Ne.symm hcol4.1,Ne.symm hcol5.1⟩,⟨Ne.symm hcol2.2,Ne.symm hcol3.2.1,Ne.symm hcol4.2.1,Ne.symm hcol5.2.1⟩,⟨Ne.symm hcol3.2.2,Ne.symm hcol4.2.2.1,Ne.symm hcol5.2.2.1⟩,⟨Ne.symm hcol4.2.2.2,Ne.symm hcol5.2.2.2.1⟩,Ne.symm hcol5.2.2.2.2⟩


end Model
end RainbowSix
