import RainbowSix.Graph
import RainbowSix.Relabel
import RainbowSix.Check

namespace RainbowSix.Graph

variable {V : Type} [DecidableEq V] (G : Graph V)

private theorem ordered_extras (hp : G.Proper) {u v w : V} (hd : 4 ≤ G.deg u) :
    ∃ x y, G.adj u x = true ∧ G.adj u y = true ∧
      x ≠ v ∧ x ≠ w ∧ y ≠ v ∧ y ≠ w ∧ G.color u x < G.color u y := by
  let ns := ((G.neighbors u).erase v).erase w
  have hn : ns.Nodup := ((G.nodup_neighbors u).erase v).erase w
  have hlen : 2 ≤ ns.length := by
    have h1 := List.le_length_erase v (G.neighbors u)
    have h2 := List.le_length_erase w ((G.neighbors u).erase v)
    change 4 ≤ (G.neighbors u).length at hd
    change 2 ≤ (((G.neighbors u).erase v).erase w).length
    omega
  have hm {x : V} (hx : x ∈ ns) : x ≠ v ∧ x ≠ w ∧ G.adj u x = true := by
    have ⟨hw,hx⟩ := (((G.nodup_neighbors u).erase v).mem_erase_iff).mp hx
    have ⟨hv,hg⟩ := ((G.nodup_neighbors u).mem_erase_iff).mp hx
    exact ⟨hv,hw,G.mem_neighbors.mp hg⟩
  match he : ns with
  | [] => simp [he] at hlen
  | [_] => simp [he] at hlen
  | x::y::t =>
    have hnx : x ≠ y := by
      intro h
      exact (List.nodup_cons.mp hn).1 (by simp [h])
    have ⟨xv,xw,hx⟩ := hm (x := x) (by simp [he])
    have ⟨yv,yw,hy⟩ := hm (x := y) (by simp [he])
    have hc := G.color_ne hp hx hy hnx
    by_cases h : G.color u x < G.color u y
    · exact ⟨x,y,hx,hy,xv,xw,yv,yw,h⟩
    · exact ⟨y,x,hy,hx,yv,yw,xv,xw,by omega⟩

omit [DecidableEq V] in
private theorem color_of_outside_neighbor (no : ¬ G.HasSix) {x u : V} {tail : List V}
    (hlen : tail.length = 5) (hx : x ∉ u :: tail) (he : G.adj x u = true)
    (hp : G.RainbowPath (u :: tail)) : G.color x u ∈ G.pathColors (u :: tail) := by
  apply Classical.byContradiction
  intro outside
  apply no
  exact ⟨x::u::tail, by simp [hlen], List.nodup_cons.mpr ⟨hx,hp.1⟩,
    ⟨he,hp.2.1⟩, List.nodup_cons.mpr ⟨outside,hp.2.2⟩⟩

private def thetaRename (cs : List Nat) (x : Nat) : Nat :=
  match cs with
  | [] => x
  | y :: ys => if x = y then 0 else thetaRename ys x + 1

private theorem thetaRename_inj (cs : List Nat) {a b : Nat}
    (h : thetaRename cs a = thetaRename cs b) : a = b := by
  induction cs with
  | nil => exact h
  | cons c cs ih =>
    simp only [thetaRename] at h
    by_cases ha : a = c <;> by_cases hb : b = c <;> simp [ha,hb] at h
    · exact ha.trans hb.symm
    · exact ih h

private theorem conflict_unique_count {a b c d : Nat}
    (h : ∀ p q : Nat × Nat, p ∈ Check.thetaConflicts → q ∈ Check.thetaConflicts →
      (p.1 = a ∨ p.1 = b) → (p.2 = c ∨ p.2 = d) →
      (q.1 = a ∨ q.1 = b) → (q.2 = c ∨ q.2 = d) → p = q) :
    Check.thetaConflictCount a b c d ≤ 1 := by
  let f := fun (p : Nat × Nat) => (p.1 == a || p.1 == b) && (p.2 == c || p.2 == d)
  let xs := Check.thetaConflicts.filter f
  change xs.length ≤ 1
  have hn : xs.Nodup :=
    List.Pairwise.sublist (List.filter_sublist _) (by decide : Check.thetaConflicts.Nodup)
  apply Classical.byContradiction
  intro bad
  match e : xs with
  | [] => simp [e] at bad
  | [_] => simp [e] at bad
  | p :: q :: ps =>
    have hp : p ∈ xs := by simp [e]
    have hq : q ∈ xs := by simp [e]
    have ⟨hpm,hpf⟩ := List.mem_filter.mp hp
    have ⟨hqm,hqf⟩ := List.mem_filter.mp hq
    have hp' : (p.1 = a ∨ p.1 = b) ∧ (p.2 = c ∨ p.2 = d) := by simpa [f] using hpf
    have hq' : (q.1 = a ∨ q.1 = b) ∧ (q.2 = c ∨ q.2 = d) := by simpa [f] using hqf
    have hEq := h p q hpm hqm hp'.1 hp'.2 hq'.1 hq'.2
    exact (List.nodup_cons.mp hn).1 (by simp [hEq])

/-- Two nonshared rim vertices beside the same chord end cannot both
have degree at least four in a rainbow theta without a six-edge path. -/
theorem hasSix_of_theta_labeled (hp : G.Proper) {side : V → Bool}
    (hb : G.Bipartite side) (hk : G.K23Free)
    (v0 v1 v2 v3 v4 v5 : V)
    (hn : [v0,v1,v2,v3,v4,v5].Nodup)
    (e01 : G.adj v0 v1 = true)
    (e02 : G.adj v0 v2 = true)
    (e23 : G.adj v2 v3 = true)
    (e31 : G.adj v3 v1 = true)
    (e04 : G.adj v0 v4 = true)
    (e45 : G.adj v4 v5 = true)
    (e51 : G.adj v5 v1 = true)
    (c01 : G.color v0 v1 = 0)
    (c02 : G.color v0 v2 = 1)
    (c23 : G.color v2 v3 = 2)
    (c31 : G.color v3 v1 = 3)
    (c04 : G.color v0 v4 = 4)
    (c45 : G.color v4 v5 = 5)
    (c51 : G.color v5 v1 = 6)
    (d2 : 4 ≤ G.deg v2) (d4 : 4 ≤ G.deg v4) : G.HasSix := by
  apply Classical.byContradiction
  intro hno
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
    not_false_eq_true,and_true] at hn
  have n01 : v0 ≠ v1 := hn.1.1
  have n10 := Ne.symm n01
  have n02 : v0 ≠ v2 := hn.1.2.1
  have n20 := Ne.symm n02
  have n03 : v0 ≠ v3 := hn.1.2.2.1
  have n30 := Ne.symm n03
  have n04 : v0 ≠ v4 := hn.1.2.2.2.1
  have n40 := Ne.symm n04
  have n05 : v0 ≠ v5 := hn.1.2.2.2.2
  have n50 := Ne.symm n05
  have n12 : v1 ≠ v2 := hn.2.1.1
  have n21 := Ne.symm n12
  have n13 : v1 ≠ v3 := hn.2.1.2.1
  have n31 := Ne.symm n13
  have n14 : v1 ≠ v4 := hn.2.1.2.2.1
  have n41 := Ne.symm n14
  have n15 : v1 ≠ v5 := hn.2.1.2.2.2
  have n51 := Ne.symm n15
  have n23 : v2 ≠ v3 := hn.2.2.1.1
  have n32 := Ne.symm n23
  have n24 : v2 ≠ v4 := hn.2.2.1.2.1
  have n42 := Ne.symm n24
  have n25 : v2 ≠ v5 := hn.2.2.1.2.2
  have n52 := Ne.symm n25
  have n34 : v3 ≠ v4 := hn.2.2.2.1.1
  have n43 := Ne.symm n34
  have n35 : v3 ≠ v5 := hn.2.2.2.1.2
  have n53 := Ne.symm n35
  have n45 : v4 ≠ v5 := hn.2.2.2.2
  have n54 := Ne.symm n45
  have e10 := G.flip e01
  have c10 := (G.color_symm v1 v0).trans c01
  have e20 := G.flip e02
  have c20 := (G.color_symm v2 v0).trans c02
  have e32 := G.flip e23
  have c32 := (G.color_symm v3 v2).trans c23
  have e13 := G.flip e31
  have c13 := (G.color_symm v1 v3).trans c31
  have e40 := G.flip e04
  have c40 := (G.color_symm v4 v0).trans c04
  have e54 := G.flip e45
  have c54 := (G.color_symm v5 v4).trans c45
  have e15 := G.flip e51
  have c15 := (G.color_symm v1 v5).trans c51
  have s21 := G.bip2 hb e20 e01
  have s41 := G.bip2 hb e40 e01
  have s24 := G.bip2 hb e20 e04
  have outside2 {x : V} (hx : G.adj v2 x = true) (h0 : x ≠ v0) (h3 : x ≠ v3) :
      x ∉ [v0,v1,v2,v3,v4,v5] := by
    intro he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0 rfl
    · exact (hb hx) s21
    · exact G.ne_of_adj hx rfl
    · exact h3 rfl
    · exact (hb hx) s24
    · exact hk n05 n12 n14 n24 e01 e02 e04 e51 (G.flip hx) e54
  have outside4 {y : V} (hy : G.adj v4 y = true) (h0 : y ≠ v0) (h5 : y ≠ v5) :
      y ∉ [v0,v1,v2,v3,v4,v5] := by
    intro he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0 rfl
    · exact (hb hy) s41
    · exact (hb hy) s24.symm
    · exact hk n03 n12 n14 n24 e01 e02 e04 e31 e32 (G.flip hy)
    · exact G.ne_of_adj hy rfl
    · exact h5 rfl
  have cap2 {x : V} (hx : G.adj v2 x = true) (nx : x ∉ [v0,v1,v2,v3,v4,v5]) :
      G.color v2 x = 3 ∨ G.color v2 x = 4 ∨ G.color v2 x = 5 := by
    have nq : x ≠ v0 ∧ x ≠ v1 ∧ x ≠ v2 ∧ x ≠ v3 ∧ x ≠ v4 ∧ x ≠ v5 := by simpa using nx
    have q2p0p4p5p1p3 : G.RainbowPath [v2,v0,v4,v5,v1,v3] := by
      refine ⟨?_,?_,?_⟩
      · simp [List.nodup_cons,List.mem_cons,n20,n24,n25,n21,n23,n04,n05,n01,n03,n45,n41,n43,n51,n53,n13]
      · exact ⟨e20,e04,e45,e51,e13,trivial⟩
      · simp only [Graph.pathColors,c20,c04,c45,c51,c13]; decide
    have m0 := G.color_of_outside_neighbor hno (tail := [v0,v4,v5,v1,v3]) (by rfl)
        (by simp [nq.1,nq.2.1,nq.2.2.1,nq.2.2.2.1,nq.2.2.2.2.1,nq.2.2.2.2.2]) (G.flip hx) q2p0p4p5p1p3
    rw [G.color_symm x v2] at m0
    simp only [Graph.pathColors,c20,c04,c45,c51,c13,List.mem_cons,List.not_mem_nil,or_false] at m0
    have q2p3p1p0p4p5 : G.RainbowPath [v2,v3,v1,v0,v4,v5] := by
      refine ⟨?_,?_,?_⟩
      · simp [List.nodup_cons,List.mem_cons,n23,n21,n20,n24,n25,n31,n30,n34,n35,n10,n14,n15,n04,n05,n45]
      · exact ⟨e23,e31,e10,e04,e45,trivial⟩
      · simp only [Graph.pathColors,c23,c31,c10,c04,c45]; decide
    have m1 := G.color_of_outside_neighbor hno (tail := [v3,v1,v0,v4,v5]) (by rfl)
        (by simp [nq.1,nq.2.1,nq.2.2.1,nq.2.2.2.1,nq.2.2.2.2.1,nq.2.2.2.2.2]) (G.flip hx) q2p3p1p0p4p5
    rw [G.color_symm x v2] at m1
    simp only [Graph.pathColors,c23,c31,c10,c04,c45,List.mem_cons,List.not_mem_nil,or_false] at m1
    have q2p3p1p5p4p0 : G.RainbowPath [v2,v3,v1,v5,v4,v0] := by
      refine ⟨?_,?_,?_⟩
      · simp [List.nodup_cons,List.mem_cons,n23,n21,n25,n24,n20,n31,n35,n34,n30,n15,n14,n10,n54,n50,n40]
      · exact ⟨e23,e31,e15,e54,e40,trivial⟩
      · simp only [Graph.pathColors,c23,c31,c15,c54,c40]; decide
    have m2 := G.color_of_outside_neighbor hno (tail := [v3,v1,v5,v4,v0]) (by rfl)
        (by simp [nq.1,nq.2.1,nq.2.2.1,nq.2.2.2.1,nq.2.2.2.2.1,nq.2.2.2.2.2]) (G.flip hx) q2p3p1p5p4p0
    rw [G.color_symm x v2] at m2
    simp only [Graph.pathColors,c23,c31,c15,c54,c40,List.mem_cons,List.not_mem_nil,or_false] at m2
    omega
  have cap4 {x : V} (hx : G.adj v4 x = true) (nx : x ∉ [v0,v1,v2,v3,v4,v5]) :
      G.color v4 x = 1 ∨ G.color v4 x = 2 ∨ G.color v4 x = 6 := by
    have nq : x ≠ v0 ∧ x ≠ v1 ∧ x ≠ v2 ∧ x ≠ v3 ∧ x ≠ v4 ∧ x ≠ v5 := by simpa using nx
    have q4p0p2p3p1p5 : G.RainbowPath [v4,v0,v2,v3,v1,v5] := by
      refine ⟨?_,?_,?_⟩
      · simp [List.nodup_cons,List.mem_cons,n40,n42,n43,n41,n45,n02,n03,n01,n05,n23,n21,n25,n31,n35,n15]
      · exact ⟨e40,e02,e23,e31,e15,trivial⟩
      · simp only [Graph.pathColors,c40,c02,c23,c31,c15]; decide
    have m0 := G.color_of_outside_neighbor hno (tail := [v0,v2,v3,v1,v5]) (by rfl)
        (by simp [nq.1,nq.2.1,nq.2.2.1,nq.2.2.2.1,nq.2.2.2.2.1,nq.2.2.2.2.2]) (G.flip hx) q4p0p2p3p1p5
    rw [G.color_symm x v4] at m0
    simp only [Graph.pathColors,c40,c02,c23,c31,c15,List.mem_cons,List.not_mem_nil,or_false] at m0
    have q4p5p1p0p2p3 : G.RainbowPath [v4,v5,v1,v0,v2,v3] := by
      refine ⟨?_,?_,?_⟩
      · simp [List.nodup_cons,List.mem_cons,n45,n41,n40,n42,n43,n51,n50,n52,n53,n10,n12,n13,n02,n03,n23]
      · exact ⟨e45,e51,e10,e02,e23,trivial⟩
      · simp only [Graph.pathColors,c45,c51,c10,c02,c23]; decide
    have m1 := G.color_of_outside_neighbor hno (tail := [v5,v1,v0,v2,v3]) (by rfl)
        (by simp [nq.1,nq.2.1,nq.2.2.1,nq.2.2.2.1,nq.2.2.2.2.1,nq.2.2.2.2.2]) (G.flip hx) q4p5p1p0p2p3
    rw [G.color_symm x v4] at m1
    simp only [Graph.pathColors,c45,c51,c10,c02,c23,List.mem_cons,List.not_mem_nil,or_false] at m1
    have q4p5p1p3p2p0 : G.RainbowPath [v4,v5,v1,v3,v2,v0] := by
      refine ⟨?_,?_,?_⟩
      · simp [List.nodup_cons,List.mem_cons,n45,n41,n43,n42,n40,n51,n53,n52,n50,n13,n12,n10,n32,n30,n20]
      · exact ⟨e45,e51,e13,e32,e20,trivial⟩
      · simp only [Graph.pathColors,c45,c51,c13,c32,c20]; decide
    have m2 := G.color_of_outside_neighbor hno (tail := [v5,v1,v3,v2,v0]) (by rfl)
        (by simp [nq.1,nq.2.1,nq.2.2.1,nq.2.2.2.1,nq.2.2.2.2.1,nq.2.2.2.2.2]) (G.flip hx) q4p5p1p3p2p0
    rw [G.color_symm x v4] at m2
    simp only [Graph.pathColors,c45,c51,c13,c32,c20,List.mem_cons,List.not_mem_nil,or_false] at m2
    omega
  have force {x y : V} (hx : G.adj v2 x = true) (hy : G.adj v4 y = true)
      (nx : x ∉ [v0,v1,v2,v3,v4,v5]) (ny : y ∉ [v0,v1,v2,v3,v4,v5])
      (hc : (G.color v2 x,G.color v4 y) ∈ Check.thetaConflicts) : x = y := by
    apply Classical.byContradiction
    intro neq
    have ex : x ≠ v0 ∧ x ≠ v1 ∧ x ≠ v2 ∧ x ≠ v3 ∧ x ≠ v4 ∧ x ≠ v5 := by simpa using nx
    have ey : y ≠ v0 ∧ y ≠ v1 ∧ y ≠ v2 ∧ y ≠ v3 ∧ y ≠ v4 ∧ y ≠ v5 := by simpa using ny
    simp only [Check.thetaConflicts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
    rcases hc with ⟨cx,cy⟩ | ⟨cx,cy⟩ | ⟨cx,cy⟩ | ⟨cx,cy⟩ | ⟨cx,cy⟩
    · apply hno
      refine ⟨[x,v2,v3,v1,v5,v4,y],rfl,?_,?_,?_⟩
      · simp [List.nodup_cons,List.mem_cons,n23,n21,n25,n24,n31,n35,n34,n15,n14,n54,neq,ex.1,Ne.symm (ey.1),ex.2.1,Ne.symm (ey.2.1),ex.2.2.1,Ne.symm (ey.2.2.1),ex.2.2.2.1,Ne.symm (ey.2.2.2.1),ex.2.2.2.2.1,Ne.symm (ey.2.2.2.2.1),ex.2.2.2.2.2,Ne.symm (ey.2.2.2.2.2)]
      · exact ⟨G.flip hx,e23,e31,e15,e54,hy,trivial⟩
      · simp only [Graph.pathColors,G.color_symm x v2,cx,cy,c23,c31,c15,c54]; decide
    · apply hno
      refine ⟨[x,v2,v0,v1,v5,v4,y],rfl,?_,?_,?_⟩
      · simp [List.nodup_cons,List.mem_cons,n20,n21,n25,n24,n01,n05,n04,n15,n14,n54,neq,ex.1,Ne.symm (ey.1),ex.2.1,Ne.symm (ey.2.1),ex.2.2.1,Ne.symm (ey.2.2.1),ex.2.2.2.1,Ne.symm (ey.2.2.2.1),ex.2.2.2.2.1,Ne.symm (ey.2.2.2.2.1),ex.2.2.2.2.2,Ne.symm (ey.2.2.2.2.2)]
      · exact ⟨G.flip hx,e20,e01,e15,e54,hy,trivial⟩
      · simp only [Graph.pathColors,G.color_symm x v2,cx,cy,c20,c01,c15,c54]; decide
    · apply hno
      refine ⟨[x,v2,v0,v1,v5,v4,y],rfl,?_,?_,?_⟩
      · simp [List.nodup_cons,List.mem_cons,n20,n21,n25,n24,n01,n05,n04,n15,n14,n54,neq,ex.1,Ne.symm (ey.1),ex.2.1,Ne.symm (ey.2.1),ex.2.2.1,Ne.symm (ey.2.2.1),ex.2.2.2.1,Ne.symm (ey.2.2.2.1),ex.2.2.2.2.1,Ne.symm (ey.2.2.2.2.1),ex.2.2.2.2.2,Ne.symm (ey.2.2.2.2.2)]
      · exact ⟨G.flip hx,e20,e01,e15,e54,hy,trivial⟩
      · simp only [Graph.pathColors,G.color_symm x v2,cx,cy,c20,c01,c15,c54]; decide
    · apply hno
      refine ⟨[x,v2,v3,v1,v0,v4,y],rfl,?_,?_,?_⟩
      · simp [List.nodup_cons,List.mem_cons,n23,n21,n20,n24,n31,n30,n34,n10,n14,n04,neq,ex.1,Ne.symm (ey.1),ex.2.1,Ne.symm (ey.2.1),ex.2.2.1,Ne.symm (ey.2.2.1),ex.2.2.2.1,Ne.symm (ey.2.2.2.1),ex.2.2.2.2.1,Ne.symm (ey.2.2.2.2.1),ex.2.2.2.2.2,Ne.symm (ey.2.2.2.2.2)]
      · exact ⟨G.flip hx,e23,e31,e10,e04,hy,trivial⟩
      · simp only [Graph.pathColors,G.color_symm x v2,cx,cy,c23,c31,c10,c04]; decide
    · apply hno
      refine ⟨[x,v2,v3,v1,v0,v4,y],rfl,?_,?_,?_⟩
      · simp [List.nodup_cons,List.mem_cons,n23,n21,n20,n24,n31,n30,n34,n10,n14,n04,neq,ex.1,Ne.symm (ey.1),ex.2.1,Ne.symm (ey.2.1),ex.2.2.1,Ne.symm (ey.2.2.1),ex.2.2.2.1,Ne.symm (ey.2.2.2.1),ex.2.2.2.2.1,Ne.symm (ey.2.2.2.2.1),ex.2.2.2.2.2,Ne.symm (ey.2.2.2.2.2)]
      · exact ⟨G.flip hx,e23,e31,e10,e04,hy,trivial⟩
      · simp only [Graph.pathColors,G.color_symm x v2,cx,cy,c23,c31,c10,c04]; decide
  obtain ⟨x,x',hx,hx',nx0,nx3,nx0',nx3',hxx⟩ := G.ordered_extras hp (v := v0) (w := v3) d2
  obtain ⟨y,y',hy,hy',ny0,ny5,ny0',ny5',hyy⟩ := G.ordered_extras hp (v := v0) (w := v5) d4
  have nx := outside2 hx nx0 nx3
  have nx' := outside2 hx' nx0' nx3'
  have ny := outside4 hy ny0 ny5
  have ny' := outside4 hy' ny0' ny5'
  have collision (p : Nat × Nat) (hm : p ∈ Check.thetaConflicts)
      (hl : p.1 = G.color v2 x ∨ p.1 = G.color v2 x')
      (hr : p.2 = G.color v4 y ∨ p.2 = G.color v4 y') :
      ∃ z, z ≠ v0 ∧ G.adj v2 z = true ∧ G.adj v4 z = true ∧
        G.color v2 z = p.1 ∧ G.color v4 z = p.2 := by
    obtain ⟨xl,el,nl,pl⟩ : ∃ z, G.adj v2 z = true ∧ z ∉ [v0,v1,v2,v3,v4,v5] ∧ p.1 = G.color v2 z := by
      exact hl.elim (fun h => ⟨x,hx,nx,h⟩) (fun h => ⟨x',hx',nx',h⟩)
    obtain ⟨yr,er,nr,pr⟩ : ∃ z, G.adj v4 z = true ∧ z ∉ [v0,v1,v2,v3,v4,v5] ∧ p.2 = G.color v4 z := by
      exact hr.elim (fun h => ⟨y,hy,ny,h⟩) (fun h => ⟨y',hy',ny',h⟩)
    have hsplit : (G.color v2 xl,G.color v4 yr) = p := by
      exact Prod.ext pl.symm pr.symm
    have hm' : (G.color v2 xl,G.color v4 yr) ∈ Check.thetaConflicts := by rwa [hsplit]
    have he := force el er nl nr hm'
    exact ⟨xl,fun e => nl (by simp [e]),el,he.symm ▸ er,pl.symm,by rw [he,← pr]⟩
  have hlim : Check.thetaConflictCount (G.color v2 x) (G.color v2 x')
      (G.color v4 y) (G.color v4 y') ≤ 1 := by
    apply conflict_unique_count
    intro p q hp' hq' pl pr ql qr
    obtain ⟨z,nz,ez2,ez4,zc2,zc4⟩ := collision p hp' pl pr
    obtain ⟨t,nt,et2,et4,tc2,tc4⟩ := collision q hq' ql qr
    have hzt : z = t := by
      apply Classical.byContradiction
      intro neq
      exact hk n24 (Ne.symm nz) (Ne.symm nt) neq e20 ez2 et2 e40 ez4 et4
    rw [← hzt] at tc2 tc4
    exact Prod.ext (zc2.symm.trans tc2) (zc4.symm.trans tc4)
  obtain ⟨cx,cx',cy,cy'⟩ := Check.theta_colorPairs _ _ _ _
    (cap2 hx nx) (cap2 hx' nx') (cap4 hy ny) (cap4 hy' ny') hxx hyy hlim
  have hxy : x' = y := force hx' hy nx' ny (by rw [cx',cy]; decide)
  have ex : x ≠ v0 ∧ x ≠ v1 ∧ x ≠ v2 ∧ x ≠ v3 ∧ x ≠ v4 ∧ x ≠ v5 := by simpa using nx
  have ep : x' ≠ v0 ∧ x' ≠ v1 ∧ x' ≠ v2 ∧ x' ≠ v3 ∧ x' ≠ v4 ∧ x' ≠ v5 := by simpa using nx'
  have hd : x ≠ x' := by intro h; rw [h] at hxx; exact Nat.lt_irrefl _ hxx
  have ex4 : G.adj x' v4 = true := by rw [hxy]; exact G.flip hy
  have cx4 : G.color x' v4 = 1 := by rw [hxy,G.color_symm y v4,cy]
  exact hno ⟨[x,v2,x',v4,v5,v1,v0],rfl,by
    simp [List.nodup_cons,List.mem_cons,hd,n24,n25,n21,n20,n45,n41,n40,n51,n50,n10,
      ex.1,ex.2.1,ex.2.2.1,ex.2.2.2.1,ex.2.2.2.2.1,ex.2.2.2.2.2,
      ep.1,ep.2.1,ep.2.2.1,ep.2.2.2.1,ep.2.2.2.2.1,ep.2.2.2.2.2,
      Ne.symm ep.2.2.1],
    ⟨G.flip hx,hx',ex4,e45,e51,e10,trivial⟩,by
      simp only [Graph.pathColors,G.color_symm x v2,cx,cx',cx4,c45,c51,c10]
      decide⟩

/-- Unlabeled graph-level obstruction B. The seven support colors
are required to be mutually distinct but need not have this order. -/
theorem hasSix_of_rainbow_theta (hp : G.Proper) {side : V → Bool}
    (hb : G.Bipartite side) (hk : G.K23Free)
    (v0 v1 v2 v3 v4 v5 : V)
    (hn : [v0,v1,v2,v3,v4,v5].Nodup)
    (e01 : G.adj v0 v1 = true)
    (e02 : G.adj v0 v2 = true)
    (e23 : G.adj v2 v3 = true)
    (e31 : G.adj v3 v1 = true)
    (e04 : G.adj v0 v4 = true)
    (e45 : G.adj v4 v5 = true)
    (e51 : G.adj v5 v1 = true)
    (hc : [G.color v0 v1,G.color v0 v2,G.color v2 v3,G.color v3 v1,G.color v0 v4,G.color v4 v5,G.color v5 v1].Nodup)
    (d2 : 4 ≤ G.deg v2) (d4 : 4 ≤ G.deg v4) : G.HasSix := by
  let c01 := G.color v0 v1
  let c02 := G.color v0 v2
  let c23 := G.color v2 v3
  let c31 := G.color v3 v1
  let c04 := G.color v0 v4
  let c45 := G.color v4 v5
  let c51 := G.color v5 v1
  change [c01,c02,c23,c31,c04,c45,c51].Nodup at hc
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
    not_false_eq_true,and_true] at hc
  let f := thetaRename [c01,c02,c23,c31,c04,c45,c51]
  have fi {i j : Nat} (h : f i = f j) : i = j := thetaRename_inj _ h
  have c01' : (G.recolor f).color v0 v1 = 0 := by
    change f c01 = 0
    simp [f,thetaRename]
  have c02' : (G.recolor f).color v0 v2 = 1 := by
    change f c02 = 1
    simp [f,thetaRename, Ne.symm hc.1.1]
  have c23' : (G.recolor f).color v2 v3 = 2 := by
    change f c23 = 2
    simp [f,thetaRename, Ne.symm hc.1.2.1, Ne.symm hc.2.1.1]
  have c31' : (G.recolor f).color v3 v1 = 3 := by
    change f c31 = 3
    simp [f,thetaRename, Ne.symm hc.1.2.2.1, Ne.symm hc.2.1.2.1, Ne.symm hc.2.2.1.1]
  have c04' : (G.recolor f).color v0 v4 = 4 := by
    change f c04 = 4
    simp [f,thetaRename, Ne.symm hc.1.2.2.2.1, Ne.symm hc.2.1.2.2.1, Ne.symm hc.2.2.1.2.1, Ne.symm hc.2.2.2.1.1]
  have c45' : (G.recolor f).color v4 v5 = 5 := by
    change f c45 = 5
    simp [f,thetaRename, Ne.symm hc.1.2.2.2.2.1, Ne.symm hc.2.1.2.2.2.1, Ne.symm hc.2.2.1.2.2.1, Ne.symm hc.2.2.2.1.2.1, Ne.symm hc.2.2.2.2.1.1]
  have c51' : (G.recolor f).color v5 v1 = 6 := by
    change f c51 = 6
    simp [f,thetaRename, Ne.symm hc.1.2.2.2.2.2, Ne.symm hc.2.1.2.2.2.2, Ne.symm hc.2.2.1.2.2.2, Ne.symm hc.2.2.2.1.2.2, Ne.symm hc.2.2.2.2.1.2, Ne.symm hc.2.2.2.2.2]
  apply (G.hasSix_recolor_iff f (fun h => fi h)).mp
  exact (G.recolor f).hasSix_of_theta_labeled (G.proper_recolor f (fun h => fi h) hp) hb hk
      v0 v1 v2 v3 v4 v5 hn e01 e02 e23 e31 e04 e45 e51
      c01' c02' c23' c31' c04' c45' c51' d2 d4

end RainbowSix.Graph