import RainbowSix.Prefixes

namespace RainbowSix.Graph

variable {V : Type} (G : Graph V)

set_option maxHeartbeats 2000000

/- Every branch below identifies vertices of the same bipartition class, or records their disequality. At a rejected leaf we give the repeated edge, the K₂,₃, or an explicit six-edge path. No computational assumption is used. -/

theorem seven_trace_shapes {side : V → Bool} (hb : G.Bipartite side) (hk : G.K23Free) (hno : ¬ G.HasSix)
    (v0 v1 v2 v3 v4 v5 v6 v7 : V) (hw : G.walk [v0, v1, v2, v3, v4, v5, v6, v7]) (hc : (G.pathColors [v0, v1, v2, v3, v4, v5, v6, v7]).Nodup) :
    (v0 = v4 ∧ v7 = v1 ∧ [v0, v1, v2, v3, v5, v6].Nodup) ∨ (v0 = v4 ∧ v7 = v3 ∧ [v0, v1, v2, v3, v5, v6].Nodup) ∨ (v1 = v5 ∧ [v0, v1, v2, v3, v4, v6, v7].Nodup) ∨ (v0 = v6 ∧ v3 = v7 ∧ [v0, v1, v2, v3, v4, v5].Nodup) ∨ (v2 = v6 ∧ [v0, v1, v2, v3, v4, v5, v7].Nodup) := by
  simp only [Graph.walk, and_true] at hw
  rcases hw with ⟨e0, e1, e2, e3, e4, e5, e6⟩
  simp only [Graph.pathColors, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hc
  have c0_1 : G.color (v0) (v1) ≠ G.color (v1) (v2) := hc.1.1
  have c0_2 : G.color (v0) (v1) ≠ G.color (v2) (v3) := hc.1.2.1
  have c0_3 : G.color (v0) (v1) ≠ G.color (v3) (v4) := hc.1.2.2.1
  have c0_4 : G.color (v0) (v1) ≠ G.color (v4) (v5) := hc.1.2.2.2.1
  have c0_5 : G.color (v0) (v1) ≠ G.color (v5) (v6) := hc.1.2.2.2.2.1
  have c0_6 : G.color (v0) (v1) ≠ G.color (v6) (v7) := hc.1.2.2.2.2.2
  have c1_2 : G.color (v1) (v2) ≠ G.color (v2) (v3) := hc.2.1.1
  have c1_3 : G.color (v1) (v2) ≠ G.color (v3) (v4) := hc.2.1.2.1
  have c1_4 : G.color (v1) (v2) ≠ G.color (v4) (v5) := hc.2.1.2.2.1
  have c1_5 : G.color (v1) (v2) ≠ G.color (v5) (v6) := hc.2.1.2.2.2.1
  have c1_6 : G.color (v1) (v2) ≠ G.color (v6) (v7) := hc.2.1.2.2.2.2
  have c2_3 : G.color (v2) (v3) ≠ G.color (v3) (v4) := hc.2.2.1.1
  have c2_4 : G.color (v2) (v3) ≠ G.color (v4) (v5) := hc.2.2.1.2.1
  have c2_5 : G.color (v2) (v3) ≠ G.color (v5) (v6) := hc.2.2.1.2.2.1
  have c2_6 : G.color (v2) (v3) ≠ G.color (v6) (v7) := hc.2.2.1.2.2.2
  have c3_4 : G.color (v3) (v4) ≠ G.color (v4) (v5) := hc.2.2.2.1.1
  have c3_5 : G.color (v3) (v4) ≠ G.color (v5) (v6) := hc.2.2.2.1.2.1
  have c3_6 : G.color (v3) (v4) ≠ G.color (v6) (v7) := hc.2.2.2.1.2.2
  have c4_5 : G.color (v4) (v5) ≠ G.color (v5) (v6) := hc.2.2.2.2.1.1
  have c4_6 : G.color (v4) (v5) ≠ G.color (v6) (v7) := hc.2.2.2.2.1.2
  have c5_6 : G.color (v5) (v6) ≠ G.color (v6) (v7) := hc.2.2.2.2.2
  have s2 : side v0 = side v2 := G.bip2 hb e0 e1
  have s3 : side v1 = side v3 := G.bip2 hb e1 e2
  have s4 : side v0 = side v4 := s2.trans (G.bip2 hb e2 e3)
  have s5 : side v1 = side v5 := s3.trans (G.bip2 hb e3 e4)
  have s6 : side v0 = side v6 := s4.trans (G.bip2 hb e4 e5)
  have s7 : side v1 = side v7 := s5.trans (G.bip2 hb e5 e6)
  have p0_1 : v0 ≠ v1 := fun h => (hb e0) ((congrArg side h))
  have p0_3 : v0 ≠ v3 := fun h => (hb e0) (((congrArg side h)).trans s3.symm)
  have p0_5 : v0 ≠ v5 := fun h => (hb e0) (((congrArg side h)).trans s5.symm)
  have p0_7 : v0 ≠ v7 := fun h => (hb e0) (((congrArg side h)).trans s7.symm)
  have p1_2 : v1 ≠ v2 := fun h => (hb e0) (s2.trans (congrArg side h.symm))
  have p1_4 : v1 ≠ v4 := fun h => (hb e0) (s4.trans (congrArg side h.symm))
  have p1_6 : v1 ≠ v6 := fun h => (hb e0) (s6.trans (congrArg side h.symm))
  have p2_3 : v2 ≠ v3 := fun h => (hb e0) ((s2.trans (congrArg side h)).trans s3.symm)
  have p2_5 : v2 ≠ v5 := fun h => (hb e0) ((s2.trans (congrArg side h)).trans s5.symm)
  have p2_7 : v2 ≠ v7 := fun h => (hb e0) ((s2.trans (congrArg side h)).trans s7.symm)
  have p3_4 : v3 ≠ v4 := fun h => (hb e0) ((s4.trans (congrArg side h.symm)).trans s3.symm)
  have p3_6 : v3 ≠ v6 := fun h => (hb e0) ((s6.trans (congrArg side h.symm)).trans s3.symm)
  have p4_5 : v4 ≠ v5 := fun h => (hb e0) ((s4.trans (congrArg side h)).trans s5.symm)
  have p4_7 : v4 ≠ v7 := fun h => (hb e0) ((s4.trans (congrArg side h)).trans s7.symm)
  have p5_6 : v5 ≠ v6 := fun h => (hb e0) ((s6.trans (congrArg side h.symm)).trans s5.symm)
  have p6_7 : v6 ≠ v7 := fun h => (hb e0) ((s6.trans (congrArg side h)).trans s7.symm)
  by_cases eq2 : v0 = v2
  · subst v2
    exfalso
    exact (c0_1 (G.color_symm v0 v1))
  · have q0_2 := eq2
    by_cases eq3 : v1 = v3
    · subst v3
      exfalso
      exact (c1_2 (G.color_symm v1 v2))
    · have q1_3 := eq3
      by_cases eq4 : v0 = v4
      · subst v4
        by_cases eq5 : v1 = v5
        · subst v5
          exfalso
          exact (c0_4 rfl)
        · have q1_5 := eq5
          by_cases eq5 : v3 = v5
          · subst v5
            exfalso
            exact (c3_4 (G.color_symm v3 v0))
          · have q3_5 := eq5
            by_cases eq6 : v0 = v6
            · subst v6
              exfalso
              exact (c4_5 (G.color_symm v0 v5))
            · have q0_6 := eq6
              by_cases eq6 : v2 = v6
              · subst v6
                exfalso
                exact hk q0_2 q1_3 q1_5 q3_5 e0 (G.flip e3) e4 (G.flip e1) e2 (G.flip e5)
              · have q2_6 := eq6
                by_cases eq7 : v1 = v7
                · subst v7
                  exact Or.inl ⟨rfl, rfl, by simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, p0_5, q0_6, p1_2, q1_3, q1_5, p1_6, p2_3, p2_5, q2_6, q3_5, p3_6, p5_6, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm p0_5), (Ne.symm q0_6), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm q1_5), (Ne.symm p1_6), (Ne.symm p2_3), (Ne.symm p2_5), (Ne.symm q2_6), (Ne.symm q3_5), (Ne.symm p3_6), (Ne.symm p5_6)]⟩
                · have q1_7 := eq7
                  by_cases eq7 : v3 = v7
                  · subst v7
                    exact Or.inr (Or.inl ⟨rfl, rfl, by simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, p0_5, q0_6, p1_2, q1_3, q1_5, p1_6, p2_3, p2_5, q2_6, q3_5, p3_6, p5_6, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm p0_5), (Ne.symm q0_6), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm q1_5), (Ne.symm p1_6), (Ne.symm p2_3), (Ne.symm p2_5), (Ne.symm q2_6), (Ne.symm q3_5), (Ne.symm p3_6), (Ne.symm p5_6)]⟩)
                  · have q3_7 := eq7
                    by_cases eq7 : v5 = v7
                    · subst v7
                      exfalso
                      exact (c5_6 (G.color_symm v5 v6))
                    · have q5_7 := eq7
                      exfalso
                      apply hno
                      refine ⟨[v1, v2, v3, v0, v5, v6, v7], rfl, ?_, ?_, ?_⟩
                      · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, p0_5, q0_6, p0_7, p1_2, q1_3, q1_5, p1_6, q1_7, p2_3, p2_5, q2_6, p2_7, q3_5, p3_6, q3_7, p5_6, q5_7, p6_7, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm p0_5), (Ne.symm q0_6), (Ne.symm p0_7), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm q1_5), (Ne.symm p1_6), (Ne.symm q1_7), (Ne.symm p2_3), (Ne.symm p2_5), (Ne.symm q2_6), (Ne.symm p2_7), (Ne.symm q3_5), (Ne.symm p3_6), (Ne.symm q3_7), (Ne.symm p5_6), (Ne.symm q5_7), (Ne.symm p6_7)]
                      · simp only [Graph.walk, and_true]
                        exact ⟨e1, e2, e3, e4, e5, e6⟩
                      · change [G.color (v1) (v2), G.color (v2) (v3), G.color (v3) (v0), G.color (v0) (v5), G.color (v5) (v6), G.color (v6) (v7)].Nodup
                        simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c1_2, c1_3, c1_4, c1_5, c1_6, c2_3, c2_4, c2_5, c2_6, c3_4, c3_5, c3_6, c4_5, c4_6, c5_6]
      · have q0_4 := eq4
        by_cases eq4 : v2 = v4
        · subst v4
          exfalso
          exact (c2_3 (G.color_symm v2 v3))
        · have q2_4 := eq4
          by_cases eq5 : v1 = v5
          · subst v5
            by_cases eq6 : v0 = v6
            · subst v6
              exfalso
              exact (c0_5 (G.color_symm v0 v1))
            · have q0_6 := eq6
              by_cases eq6 : v2 = v6
              · subst v6
                exfalso
                exact (c1_5 rfl)
              · have q2_6 := eq6
                by_cases eq6 : v4 = v6
                · subst v6
                  exfalso
                  exact (c4_5 (G.color_symm v4 v1))
                · have q4_6 := eq6
                  by_cases eq7 : v1 = v7
                  · subst v7
                    exfalso
                    exact (c5_6 (G.color_symm v1 v6))
                  · have q1_7 := eq7
                    by_cases eq7 : v3 = v7
                    · subst v7
                      exfalso
                      exact hk q1_3 q2_4 q2_6 q4_6 e1 (G.flip e4) e5 (G.flip e2) e3 (G.flip e6)
                    · have q3_7 := eq7
                      exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, q0_6, p0_7, p1_2, q1_3, p1_4, p1_6, q1_7, p2_3, q2_4, q2_6, p2_7, p3_4, p3_6, q3_7, q4_6, p4_7, p6_7, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm q0_6), (Ne.symm p0_7), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm p1_6), (Ne.symm q1_7), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm q2_6), (Ne.symm p2_7), (Ne.symm p3_4), (Ne.symm p3_6), (Ne.symm q3_7), (Ne.symm q4_6), (Ne.symm p4_7), (Ne.symm p6_7)]⟩))
          · have q1_5 := eq5
            by_cases eq5 : v3 = v5
            · subst v5
              exfalso
              exact (c3_4 (G.color_symm v3 v4))
            · have q3_5 := eq5
              by_cases eq6 : v0 = v6
              · subst v6
                by_cases eq7 : v1 = v7
                · subst v7
                  exfalso
                  exact (c0_6 rfl)
                · have q1_7 := eq7
                  by_cases eq7 : v3 = v7
                  · subst v7
                    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, p0_5, p1_2, q1_3, p1_4, q1_5, p2_3, q2_4, p2_5, p3_4, q3_5, p4_5, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm p0_5), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm q1_5), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm p2_5), (Ne.symm p3_4), (Ne.symm q3_5), (Ne.symm p4_5)]⟩)))
                  · have q3_7 := eq7
                    by_cases eq7 : v5 = v7
                    · subst v7
                      exfalso
                      exact (c5_6 (G.color_symm v5 v0))
                    · have q5_7 := eq7
                      exfalso
                      apply hno
                      refine ⟨[v1, v2, v3, v4, v5, v0, v7], rfl, ?_, ?_, ?_⟩
                      · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, p0_5, p0_7, p1_2, q1_3, p1_4, q1_5, q1_7, p2_3, q2_4, p2_5, p2_7, p3_4, q3_5, q3_7, p4_5, p4_7, q5_7, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm p0_5), (Ne.symm p0_7), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm q1_5), (Ne.symm q1_7), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm p2_5), (Ne.symm p2_7), (Ne.symm p3_4), (Ne.symm q3_5), (Ne.symm q3_7), (Ne.symm p4_5), (Ne.symm p4_7), (Ne.symm q5_7)]
                      · simp only [Graph.walk, and_true]
                        exact ⟨e1, e2, e3, e4, e5, e6⟩
                      · change [G.color (v1) (v2), G.color (v2) (v3), G.color (v3) (v4), G.color (v4) (v5), G.color (v5) (v0), G.color (v0) (v7)].Nodup
                        simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c1_2, c1_3, c1_4, c1_5, c1_6, c2_3, c2_4, c2_5, c2_6, c3_4, c3_5, c3_6, c4_5, c4_6, c5_6]
              · have q0_6 := eq6
                by_cases eq6 : v2 = v6
                · subst v6
                  by_cases eq7 : v1 = v7
                  · subst v7
                    exfalso
                    exact (c1_6 (G.color_symm v1 v2))
                  · have q1_7 := eq7
                    by_cases eq7 : v3 = v7
                    · subst v7
                      exfalso
                      exact (c2_6 rfl)
                    · have q3_7 := eq7
                      by_cases eq7 : v5 = v7
                      · subst v7
                        exfalso
                        exact (c5_6 (G.color_symm v5 v2))
                      · have q5_7 := eq7
                        exact Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, by simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, p0_5, p0_7, p1_2, q1_3, p1_4, q1_5, q1_7, p2_3, q2_4, p2_5, p2_7, p3_4, q3_5, q3_7, p4_5, p4_7, q5_7, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm p0_5), (Ne.symm p0_7), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm q1_5), (Ne.symm q1_7), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm p2_5), (Ne.symm p2_7), (Ne.symm p3_4), (Ne.symm q3_5), (Ne.symm q3_7), (Ne.symm p4_5), (Ne.symm p4_7), (Ne.symm q5_7)]⟩))))
                · have q2_6 := eq6
                  by_cases eq6 : v4 = v6
                  · subst v6
                    exfalso
                    exact (c4_5 (G.color_symm v4 v5))
                  · have q4_6 := eq6
                    exfalso
                    apply hno
                    refine ⟨[v0, v1, v2, v3, v4, v5, v6], rfl, ?_, ?_, ?_⟩
                    · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, p0_5, q0_6, p1_2, q1_3, p1_4, q1_5, p1_6, p2_3, q2_4, p2_5, q2_6, p3_4, q3_5, p3_6, p4_5, q4_6, p5_6]
                    · simp only [Graph.walk, and_true]
                      exact ⟨e0, e1, e2, e3, e4, e5⟩
                    · change [G.color (v0) (v1), G.color (v1) (v2), G.color (v2) (v3), G.color (v3) (v4), G.color (v4) (v5), G.color (v5) (v6)].Nodup
                      simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c0_1, c0_2, c0_3, c0_4, c0_5, c1_2, c1_3, c1_4, c1_5, c2_3, c2_4, c2_5, c3_4, c3_5, c4_5]

theorem eight_trace_shape {side : V → Bool} (hb : G.Bipartite side) (hk : G.K23Free) (hno : ¬ G.HasSix)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 : V) (hw : G.walk [v0, v1, v2, v3, v4, v5, v6, v7, v8]) (hc : (G.pathColors [v0, v1, v2, v3, v4, v5, v6, v7, v8]).Nodup) :
    v2 = v6 ∧ [v0, v1, v2, v3, v4, v5, v7, v8].Nodup := by
  simp only [Graph.walk, and_true] at hw
  rcases hw with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
  simp only [Graph.pathColors, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hc
  have c0_1 : G.color (v0) (v1) ≠ G.color (v1) (v2) := hc.1.1
  have c0_2 : G.color (v0) (v1) ≠ G.color (v2) (v3) := hc.1.2.1
  have c0_3 : G.color (v0) (v1) ≠ G.color (v3) (v4) := hc.1.2.2.1
  have c0_4 : G.color (v0) (v1) ≠ G.color (v4) (v5) := hc.1.2.2.2.1
  have c0_5 : G.color (v0) (v1) ≠ G.color (v5) (v6) := hc.1.2.2.2.2.1
  have c0_6 : G.color (v0) (v1) ≠ G.color (v6) (v7) := hc.1.2.2.2.2.2.1
  have c0_7 : G.color (v0) (v1) ≠ G.color (v7) (v8) := hc.1.2.2.2.2.2.2
  have c1_2 : G.color (v1) (v2) ≠ G.color (v2) (v3) := hc.2.1.1
  have c1_3 : G.color (v1) (v2) ≠ G.color (v3) (v4) := hc.2.1.2.1
  have c1_4 : G.color (v1) (v2) ≠ G.color (v4) (v5) := hc.2.1.2.2.1
  have c1_5 : G.color (v1) (v2) ≠ G.color (v5) (v6) := hc.2.1.2.2.2.1
  have c1_6 : G.color (v1) (v2) ≠ G.color (v6) (v7) := hc.2.1.2.2.2.2.1
  have c1_7 : G.color (v1) (v2) ≠ G.color (v7) (v8) := hc.2.1.2.2.2.2.2
  have c2_3 : G.color (v2) (v3) ≠ G.color (v3) (v4) := hc.2.2.1.1
  have c2_4 : G.color (v2) (v3) ≠ G.color (v4) (v5) := hc.2.2.1.2.1
  have c2_5 : G.color (v2) (v3) ≠ G.color (v5) (v6) := hc.2.2.1.2.2.1
  have c2_6 : G.color (v2) (v3) ≠ G.color (v6) (v7) := hc.2.2.1.2.2.2.1
  have c2_7 : G.color (v2) (v3) ≠ G.color (v7) (v8) := hc.2.2.1.2.2.2.2
  have c3_4 : G.color (v3) (v4) ≠ G.color (v4) (v5) := hc.2.2.2.1.1
  have c3_5 : G.color (v3) (v4) ≠ G.color (v5) (v6) := hc.2.2.2.1.2.1
  have c3_6 : G.color (v3) (v4) ≠ G.color (v6) (v7) := hc.2.2.2.1.2.2.1
  have c3_7 : G.color (v3) (v4) ≠ G.color (v7) (v8) := hc.2.2.2.1.2.2.2
  have c4_5 : G.color (v4) (v5) ≠ G.color (v5) (v6) := hc.2.2.2.2.1.1
  have c4_6 : G.color (v4) (v5) ≠ G.color (v6) (v7) := hc.2.2.2.2.1.2.1
  have c4_7 : G.color (v4) (v5) ≠ G.color (v7) (v8) := hc.2.2.2.2.1.2.2
  have c5_6 : G.color (v5) (v6) ≠ G.color (v6) (v7) := hc.2.2.2.2.2.1.1
  have c5_7 : G.color (v5) (v6) ≠ G.color (v7) (v8) := hc.2.2.2.2.2.1.2
  have c6_7 : G.color (v6) (v7) ≠ G.color (v7) (v8) := hc.2.2.2.2.2.2
  have s2 : side v0 = side v2 := G.bip2 hb e0 e1
  have s3 : side v1 = side v3 := G.bip2 hb e1 e2
  have s4 : side v0 = side v4 := s2.trans (G.bip2 hb e2 e3)
  have s5 : side v1 = side v5 := s3.trans (G.bip2 hb e3 e4)
  have s6 : side v0 = side v6 := s4.trans (G.bip2 hb e4 e5)
  have s7 : side v1 = side v7 := s5.trans (G.bip2 hb e5 e6)
  have s8 : side v0 = side v8 := s6.trans (G.bip2 hb e6 e7)
  have p0_1 : v0 ≠ v1 := fun h => (hb e0) ((congrArg side h))
  have p0_3 : v0 ≠ v3 := fun h => (hb e0) (((congrArg side h)).trans s3.symm)
  have p0_5 : v0 ≠ v5 := fun h => (hb e0) (((congrArg side h)).trans s5.symm)
  have p0_7 : v0 ≠ v7 := fun h => (hb e0) (((congrArg side h)).trans s7.symm)
  have p1_2 : v1 ≠ v2 := fun h => (hb e0) (s2.trans (congrArg side h.symm))
  have p1_4 : v1 ≠ v4 := fun h => (hb e0) (s4.trans (congrArg side h.symm))
  have p1_6 : v1 ≠ v6 := fun h => (hb e0) (s6.trans (congrArg side h.symm))
  have p1_8 : v1 ≠ v8 := fun h => (hb e0) (s8.trans (congrArg side h.symm))
  have p2_3 : v2 ≠ v3 := fun h => (hb e0) ((s2.trans (congrArg side h)).trans s3.symm)
  have p2_5 : v2 ≠ v5 := fun h => (hb e0) ((s2.trans (congrArg side h)).trans s5.symm)
  have p2_7 : v2 ≠ v7 := fun h => (hb e0) ((s2.trans (congrArg side h)).trans s7.symm)
  have p3_4 : v3 ≠ v4 := fun h => (hb e0) ((s4.trans (congrArg side h.symm)).trans s3.symm)
  have p3_6 : v3 ≠ v6 := fun h => (hb e0) ((s6.trans (congrArg side h.symm)).trans s3.symm)
  have p3_8 : v3 ≠ v8 := fun h => (hb e0) ((s8.trans (congrArg side h.symm)).trans s3.symm)
  have p4_5 : v4 ≠ v5 := fun h => (hb e0) ((s4.trans (congrArg side h)).trans s5.symm)
  have p4_7 : v4 ≠ v7 := fun h => (hb e0) ((s4.trans (congrArg side h)).trans s7.symm)
  have p5_6 : v5 ≠ v6 := fun h => (hb e0) ((s6.trans (congrArg side h.symm)).trans s5.symm)
  have p5_8 : v5 ≠ v8 := fun h => (hb e0) ((s8.trans (congrArg side h.symm)).trans s5.symm)
  have p6_7 : v6 ≠ v7 := fun h => (hb e0) ((s6.trans (congrArg side h)).trans s7.symm)
  have p7_8 : v7 ≠ v8 := fun h => (hb e0) ((s8.trans (congrArg side h.symm)).trans s7.symm)
  by_cases eq2 : v0 = v2
  · subst v2
    exfalso
    exact (c0_1 (G.color_symm v0 v1))
  · have q0_2 := eq2
    by_cases eq3 : v1 = v3
    · subst v3
      exfalso
      exact (c1_2 (G.color_symm v1 v2))
    · have q1_3 := eq3
      by_cases eq4 : v0 = v4
      · subst v4
        by_cases eq5 : v1 = v5
        · subst v5
          exfalso
          exact (c0_4 rfl)
        · have q1_5 := eq5
          by_cases eq5 : v3 = v5
          · subst v5
            exfalso
            exact (c3_4 (G.color_symm v3 v0))
          · have q3_5 := eq5
            by_cases eq6 : v0 = v6
            · subst v6
              exfalso
              exact (c4_5 (G.color_symm v0 v5))
            · have q0_6 := eq6
              by_cases eq6 : v2 = v6
              · subst v6
                exfalso
                exact hk q0_2 q1_3 q1_5 q3_5 e0 (G.flip e3) e4 (G.flip e1) e2 (G.flip e5)
              · have q2_6 := eq6
                by_cases eq7 : v1 = v7
                · subst v7
                  by_cases eq8 : v0 = v8
                  · subst v8
                    exfalso
                    exact (c0_7 (G.color_symm v0 v1))
                  · have q0_8 := eq8
                    by_cases eq8 : v2 = v8
                    · subst v8
                      exfalso
                      exact (c1_7 rfl)
                    · have q2_8 := eq8
                      by_cases eq8 : v6 = v8
                      · subst v8
                        exfalso
                        exact (c6_7 (G.color_symm v6 v1))
                      · have q6_8 := eq8
                        exfalso
                        apply hno
                        refine ⟨[v2, v3, v0, v5, v6, v1, v8], rfl, ?_, ?_, ?_⟩
                        · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, p0_5, q0_6, q0_8, p1_2, q1_3, q1_5, p1_6, p1_8, p2_3, p2_5, q2_6, q2_8, q3_5, p3_6, p3_8, p5_6, p5_8, q6_8, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm p0_5), (Ne.symm q0_6), (Ne.symm q0_8), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm q1_5), (Ne.symm p1_6), (Ne.symm p1_8), (Ne.symm p2_3), (Ne.symm p2_5), (Ne.symm q2_6), (Ne.symm q2_8), (Ne.symm q3_5), (Ne.symm p3_6), (Ne.symm p3_8), (Ne.symm p5_6), (Ne.symm p5_8), (Ne.symm q6_8)]
                        · simp only [Graph.walk, and_true]
                          exact ⟨e2, e3, e4, e5, e6, e7⟩
                        · change [G.color (v2) (v3), G.color (v3) (v0), G.color (v0) (v5), G.color (v5) (v6), G.color (v6) (v1), G.color (v1) (v8)].Nodup
                          simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c2_3, c2_4, c2_5, c2_6, c2_7, c3_4, c3_5, c3_6, c3_7, c4_5, c4_6, c4_7, c5_6, c5_7, c6_7]
                · have q1_7 := eq7
                  by_cases eq7 : v3 = v7
                  · subst v7
                    by_cases eq8 : v0 = v8
                    · subst v8
                      exfalso
                      exact (c3_7 rfl)
                    · have q0_8 := eq8
                      by_cases eq8 : v2 = v8
                      · subst v8
                        exfalso
                        exact (c2_7 (G.color_symm v2 v3))
                      · have q2_8 := eq8
                        by_cases eq8 : v6 = v8
                        · subst v8
                          exfalso
                          exact (c6_7 (G.color_symm v6 v3))
                        · have q6_8 := eq8
                          exfalso
                          apply hno
                          refine ⟨[v2, v1, v0, v5, v6, v3, v8], rfl, ?_, ?_, ?_⟩
                          · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, p0_5, q0_6, q0_8, p1_2, q1_3, q1_5, p1_6, p1_8, p2_3, p2_5, q2_6, q2_8, q3_5, p3_6, p3_8, p5_6, p5_8, q6_8, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm p0_5), (Ne.symm q0_6), (Ne.symm q0_8), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm q1_5), (Ne.symm p1_6), (Ne.symm p1_8), (Ne.symm p2_3), (Ne.symm p2_5), (Ne.symm q2_6), (Ne.symm q2_8), (Ne.symm q3_5), (Ne.symm p3_6), (Ne.symm p3_8), (Ne.symm p5_6), (Ne.symm p5_8), (Ne.symm q6_8)]
                          · simp only [Graph.walk, and_true]
                            exact ⟨(G.flip e1), (G.flip e0), e4, e5, e6, e7⟩
                          · change [G.color (v2) (v1), G.color (v1) (v0), G.color (v0) (v5), G.color (v5) (v6), G.color (v6) (v3), G.color (v3) (v8)].Nodup
                            rw [G.color_symm v2 v1, G.color_symm v1 v0]
                            simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, (Ne.symm c0_1), c1_4, c1_5, c1_6, c1_7, c0_4, c0_5, c0_6, c0_7, c4_5, c4_6, c4_7, c5_6, c5_7, c6_7]
                  · have q3_7 := eq7
                    by_cases eq7 : v5 = v7
                    · subst v7
                      exfalso
                      exact (c5_6 (G.color_symm v5 v6))
                    · have q5_7 := eq7
                      exfalso
                      apply hno
                      refine ⟨[v1, v2, v3, v0, v5, v6, v7], rfl, ?_, ?_, ?_⟩
                      · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, p0_5, q0_6, p0_7, p1_2, q1_3, q1_5, p1_6, q1_7, p2_3, p2_5, q2_6, p2_7, q3_5, p3_6, q3_7, p5_6, q5_7, p6_7, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm p0_5), (Ne.symm q0_6), (Ne.symm p0_7), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm q1_5), (Ne.symm p1_6), (Ne.symm q1_7), (Ne.symm p2_3), (Ne.symm p2_5), (Ne.symm q2_6), (Ne.symm p2_7), (Ne.symm q3_5), (Ne.symm p3_6), (Ne.symm q3_7), (Ne.symm p5_6), (Ne.symm q5_7), (Ne.symm p6_7)]
                      · simp only [Graph.walk, and_true]
                        exact ⟨e1, e2, e3, e4, e5, e6⟩
                      · change [G.color (v1) (v2), G.color (v2) (v3), G.color (v3) (v0), G.color (v0) (v5), G.color (v5) (v6), G.color (v6) (v7)].Nodup
                        simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c1_2, c1_3, c1_4, c1_5, c1_6, c2_3, c2_4, c2_5, c2_6, c3_4, c3_5, c3_6, c4_5, c4_6, c5_6]
      · have q0_4 := eq4
        by_cases eq4 : v2 = v4
        · subst v4
          exfalso
          exact (c2_3 (G.color_symm v2 v3))
        · have q2_4 := eq4
          by_cases eq5 : v1 = v5
          · subst v5
            by_cases eq6 : v0 = v6
            · subst v6
              exfalso
              exact (c0_5 (G.color_symm v0 v1))
            · have q0_6 := eq6
              by_cases eq6 : v2 = v6
              · subst v6
                exfalso
                exact (c1_5 rfl)
              · have q2_6 := eq6
                by_cases eq6 : v4 = v6
                · subst v6
                  exfalso
                  exact (c4_5 (G.color_symm v4 v1))
                · have q4_6 := eq6
                  by_cases eq7 : v1 = v7
                  · subst v7
                    exfalso
                    exact (c5_6 (G.color_symm v1 v6))
                  · have q1_7 := eq7
                    by_cases eq7 : v3 = v7
                    · subst v7
                      exfalso
                      exact hk q1_3 q2_4 q2_6 q4_6 e1 (G.flip e4) e5 (G.flip e2) e3 (G.flip e6)
                    · have q3_7 := eq7
                      by_cases eq8 : v0 = v8
                      · subst v8
                        exfalso
                        apply hno
                        refine ⟨[v0, v7, v6, v1, v2, v3, v4], rfl, ?_, ?_, ?_⟩
                        · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, q0_6, p0_7, p1_2, q1_3, p1_4, p1_6, q1_7, p2_3, q2_4, q2_6, p2_7, p3_4, p3_6, q3_7, q4_6, p4_7, p6_7, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm q0_6), (Ne.symm p0_7), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm p1_6), (Ne.symm q1_7), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm q2_6), (Ne.symm p2_7), (Ne.symm p3_4), (Ne.symm p3_6), (Ne.symm q3_7), (Ne.symm q4_6), (Ne.symm p4_7), (Ne.symm p6_7)]
                        · simp only [Graph.walk, and_true]
                          exact ⟨(G.flip e7), (G.flip e6), (G.flip e5), e1, e2, e3⟩
                        · change [G.color (v0) (v7), G.color (v7) (v6), G.color (v6) (v1), G.color (v1) (v2), G.color (v2) (v3), G.color (v3) (v4)].Nodup
                          rw [G.color_symm v0 v7, G.color_symm v7 v6, G.color_symm v6 v1]
                          simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, (Ne.symm c6_7), (Ne.symm c5_7), (Ne.symm c1_7), (Ne.symm c2_7), (Ne.symm c3_7), (Ne.symm c5_6), (Ne.symm c1_6), (Ne.symm c2_6), (Ne.symm c3_6), (Ne.symm c1_5), (Ne.symm c2_5), (Ne.symm c3_5), c1_2, c1_3, c2_3]
                      · have q0_8 := eq8
                        by_cases eq8 : v2 = v8
                        · subst v8
                          exfalso
                          apply hno
                          refine ⟨[v0, v1, v4, v3, v2, v7, v6], rfl, ?_, ?_, ?_⟩
                          · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, q0_6, p0_7, p1_2, q1_3, p1_4, p1_6, q1_7, p2_3, q2_4, q2_6, p2_7, p3_4, p3_6, q3_7, q4_6, p4_7, p6_7, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm q0_6), (Ne.symm p0_7), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm p1_6), (Ne.symm q1_7), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm q2_6), (Ne.symm p2_7), (Ne.symm p3_4), (Ne.symm p3_6), (Ne.symm q3_7), (Ne.symm q4_6), (Ne.symm p4_7), (Ne.symm p6_7)]
                          · simp only [Graph.walk, and_true]
                            exact ⟨e0, (G.flip e4), (G.flip e3), (G.flip e2), (G.flip e7), (G.flip e6)⟩
                          · change [G.color (v0) (v1), G.color (v1) (v4), G.color (v4) (v3), G.color (v3) (v2), G.color (v2) (v7), G.color (v7) (v6)].Nodup
                            rw [G.color_symm v1 v4, G.color_symm v4 v3, G.color_symm v3 v2, G.color_symm v2 v7, G.color_symm v7 v6]
                            simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c0_4, c0_3, c0_2, c0_7, c0_6, (Ne.symm c3_4), (Ne.symm c2_4), c4_7, c4_6, (Ne.symm c2_3), c3_7, c3_6, c2_7, c2_6, (Ne.symm c6_7)]
                        · have q2_8 := eq8
                          by_cases eq8 : v4 = v8
                          · subst v8
                            exfalso
                            apply hno
                            refine ⟨[v0, v1, v2, v3, v4, v7, v6], rfl, ?_, ?_, ?_⟩
                            · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, q0_6, p0_7, p1_2, q1_3, p1_4, p1_6, q1_7, p2_3, q2_4, q2_6, p2_7, p3_4, p3_6, q3_7, q4_6, p4_7, p6_7, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm q0_6), (Ne.symm p0_7), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm p1_6), (Ne.symm q1_7), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm q2_6), (Ne.symm p2_7), (Ne.symm p3_4), (Ne.symm p3_6), (Ne.symm q3_7), (Ne.symm q4_6), (Ne.symm p4_7), (Ne.symm p6_7)]
                            · simp only [Graph.walk, and_true]
                              exact ⟨e0, e1, e2, e3, (G.flip e7), (G.flip e6)⟩
                            · change [G.color (v0) (v1), G.color (v1) (v2), G.color (v2) (v3), G.color (v3) (v4), G.color (v4) (v7), G.color (v7) (v6)].Nodup
                              rw [G.color_symm v4 v7, G.color_symm v7 v6]
                              simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c0_1, c0_2, c0_3, c0_7, c0_6, c1_2, c1_3, c1_7, c1_6, c2_3, c2_7, c2_6, c3_7, c3_6, (Ne.symm c6_7)]
                          · have q4_8 := eq8
                            by_cases eq8 : v6 = v8
                            · subst v8
                              exfalso
                              exact (c6_7 (G.color_symm v6 v7))
                            · have q6_8 := eq8
                              exfalso
                              apply hno
                              refine ⟨[v2, v3, v4, v1, v6, v7, v8], rfl, ?_, ?_, ?_⟩
                              · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, q0_6, p0_7, q0_8, p1_2, q1_3, p1_4, p1_6, q1_7, p1_8, p2_3, q2_4, q2_6, p2_7, q2_8, p3_4, p3_6, q3_7, p3_8, q4_6, p4_7, q4_8, p6_7, q6_8, p7_8, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm q0_6), (Ne.symm p0_7), (Ne.symm q0_8), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm p1_6), (Ne.symm q1_7), (Ne.symm p1_8), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm q2_6), (Ne.symm p2_7), (Ne.symm q2_8), (Ne.symm p3_4), (Ne.symm p3_6), (Ne.symm q3_7), (Ne.symm p3_8), (Ne.symm q4_6), (Ne.symm p4_7), (Ne.symm q4_8), (Ne.symm p6_7), (Ne.symm q6_8), (Ne.symm p7_8)]
                              · simp only [Graph.walk, and_true]
                                exact ⟨e2, e3, e4, e5, e6, e7⟩
                              · change [G.color (v2) (v3), G.color (v3) (v4), G.color (v4) (v1), G.color (v1) (v6), G.color (v6) (v7), G.color (v7) (v8)].Nodup
                                simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c2_3, c2_4, c2_5, c2_6, c2_7, c3_4, c3_5, c3_6, c3_7, c4_5, c4_6, c4_7, c5_6, c5_7, c6_7]
          · have q1_5 := eq5
            by_cases eq5 : v3 = v5
            · subst v5
              exfalso
              exact (c3_4 (G.color_symm v3 v4))
            · have q3_5 := eq5
              by_cases eq6 : v0 = v6
              · subst v6
                by_cases eq7 : v1 = v7
                · subst v7
                  exfalso
                  exact (c0_6 rfl)
                · have q1_7 := eq7
                  by_cases eq7 : v3 = v7
                  · subst v7
                    by_cases eq8 : v0 = v8
                    · subst v8
                      exfalso
                      exact (c6_7 (G.color_symm v0 v3))
                    · have q0_8 := eq8
                      by_cases eq8 : v2 = v8
                      · subst v8
                        exfalso
                        exact (c2_7 (G.color_symm v2 v3))
                      · have q2_8 := eq8
                        by_cases eq8 : v4 = v8
                        · subst v8
                          exfalso
                          exact (c3_7 rfl)
                        · have q4_8 := eq8
                          exfalso
                          apply hno
                          refine ⟨[v2, v1, v0, v5, v4, v3, v8], rfl, ?_, ?_, ?_⟩
                          · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, p0_5, q0_8, p1_2, q1_3, p1_4, q1_5, p1_8, p2_3, q2_4, p2_5, q2_8, p3_4, q3_5, p3_8, p4_5, q4_8, p5_8, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm p0_5), (Ne.symm q0_8), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm q1_5), (Ne.symm p1_8), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm p2_5), (Ne.symm q2_8), (Ne.symm p3_4), (Ne.symm q3_5), (Ne.symm p3_8), (Ne.symm p4_5), (Ne.symm q4_8), (Ne.symm p5_8)]
                          · simp only [Graph.walk, and_true]
                            exact ⟨(G.flip e1), (G.flip e0), (G.flip e5), (G.flip e4), (G.flip e3), e7⟩
                          · change [G.color (v2) (v1), G.color (v1) (v0), G.color (v0) (v5), G.color (v5) (v4), G.color (v4) (v3), G.color (v3) (v8)].Nodup
                            rw [G.color_symm v2 v1, G.color_symm v1 v0, G.color_symm v0 v5, G.color_symm v5 v4, G.color_symm v4 v3]
                            simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, (Ne.symm c0_1), c1_5, c1_4, c1_3, c1_7, c0_5, c0_4, c0_3, c0_7, (Ne.symm c4_5), (Ne.symm c3_5), c5_7, (Ne.symm c3_4), c4_7, c3_7]
                  · have q3_7 := eq7
                    by_cases eq7 : v5 = v7
                    · subst v7
                      exfalso
                      exact (c5_6 (G.color_symm v5 v0))
                    · have q5_7 := eq7
                      exfalso
                      apply hno
                      refine ⟨[v1, v2, v3, v4, v5, v0, v7], rfl, ?_, ?_, ?_⟩
                      · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, p0_5, p0_7, p1_2, q1_3, p1_4, q1_5, q1_7, p2_3, q2_4, p2_5, p2_7, p3_4, q3_5, q3_7, p4_5, p4_7, q5_7, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm p0_5), (Ne.symm p0_7), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm q1_5), (Ne.symm q1_7), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm p2_5), (Ne.symm p2_7), (Ne.symm p3_4), (Ne.symm q3_5), (Ne.symm q3_7), (Ne.symm p4_5), (Ne.symm p4_7), (Ne.symm q5_7)]
                      · simp only [Graph.walk, and_true]
                        exact ⟨e1, e2, e3, e4, e5, e6⟩
                      · change [G.color (v1) (v2), G.color (v2) (v3), G.color (v3) (v4), G.color (v4) (v5), G.color (v5) (v0), G.color (v0) (v7)].Nodup
                        simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c1_2, c1_3, c1_4, c1_5, c1_6, c2_3, c2_4, c2_5, c2_6, c3_4, c3_5, c3_6, c4_5, c4_6, c5_6]
              · have q0_6 := eq6
                by_cases eq6 : v2 = v6
                · subst v6
                  by_cases eq7 : v1 = v7
                  · subst v7
                    exfalso
                    exact (c1_6 (G.color_symm v1 v2))
                  · have q1_7 := eq7
                    by_cases eq7 : v3 = v7
                    · subst v7
                      exfalso
                      exact (c2_6 rfl)
                    · have q3_7 := eq7
                      by_cases eq7 : v5 = v7
                      · subst v7
                        exfalso
                        exact (c5_6 (G.color_symm v5 v2))
                      · have q5_7 := eq7
                        by_cases eq8 : v0 = v8
                        · subst v8
                          exfalso
                          apply hno
                          refine ⟨[v1, v0, v7, v2, v3, v4, v5], rfl, ?_, ?_, ?_⟩
                          · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, p0_5, p0_7, p1_2, q1_3, p1_4, q1_5, q1_7, p2_3, q2_4, p2_5, p2_7, p3_4, q3_5, q3_7, p4_5, p4_7, q5_7, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm p0_5), (Ne.symm p0_7), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm q1_5), (Ne.symm q1_7), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm p2_5), (Ne.symm p2_7), (Ne.symm p3_4), (Ne.symm q3_5), (Ne.symm q3_7), (Ne.symm p4_5), (Ne.symm p4_7), (Ne.symm q5_7)]
                          · simp only [Graph.walk, and_true]
                            exact ⟨(G.flip e0), (G.flip e7), (G.flip e6), e2, e3, e4⟩
                          · change [G.color (v1) (v0), G.color (v0) (v7), G.color (v7) (v2), G.color (v2) (v3), G.color (v3) (v4), G.color (v4) (v5)].Nodup
                            rw [G.color_symm v1 v0, G.color_symm v0 v7, G.color_symm v7 v2]
                            simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c0_7, c0_6, c0_2, c0_3, c0_4, (Ne.symm c6_7), (Ne.symm c2_7), (Ne.symm c3_7), (Ne.symm c4_7), (Ne.symm c2_6), (Ne.symm c3_6), (Ne.symm c4_6), c2_3, c2_4, c3_4]
                        · have q0_8 := eq8
                          by_cases eq8 : v2 = v8
                          · subst v8
                            exfalso
                            exact (c6_7 (G.color_symm v2 v7))
                          · have q2_8 := eq8
                            by_cases eq8 : v4 = v8
                            · subst v8
                              exfalso
                              exact hk q2_4 q3_5 q3_7 q5_7 e2 (G.flip e5) e6 (G.flip e3) e4 (G.flip e7)
                            · have q4_8 := eq8
                              exact ⟨rfl, by simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, p0_5, p0_7, q0_8, p1_2, q1_3, p1_4, q1_5, q1_7, p1_8, p2_3, q2_4, p2_5, p2_7, q2_8, p3_4, q3_5, q3_7, p3_8, p4_5, p4_7, q4_8, q5_7, p5_8, p7_8, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm p0_5), (Ne.symm p0_7), (Ne.symm q0_8), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm q1_5), (Ne.symm q1_7), (Ne.symm p1_8), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm p2_5), (Ne.symm p2_7), (Ne.symm q2_8), (Ne.symm p3_4), (Ne.symm q3_5), (Ne.symm q3_7), (Ne.symm p3_8), (Ne.symm p4_5), (Ne.symm p4_7), (Ne.symm q4_8), (Ne.symm q5_7), (Ne.symm p5_8), (Ne.symm p7_8)]⟩
                · have q2_6 := eq6
                  by_cases eq6 : v4 = v6
                  · subst v6
                    exfalso
                    exact (c4_5 (G.color_symm v4 v5))
                  · have q4_6 := eq6
                    exfalso
                    apply hno
                    refine ⟨[v0, v1, v2, v3, v4, v5, v6], rfl, ?_, ?_, ?_⟩
                    · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, p0_5, q0_6, p1_2, q1_3, p1_4, q1_5, p1_6, p2_3, q2_4, p2_5, q2_6, p3_4, q3_5, p3_6, p4_5, q4_6, p5_6, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm p0_5), (Ne.symm q0_6), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm q1_5), (Ne.symm p1_6), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm p2_5), (Ne.symm q2_6), (Ne.symm p3_4), (Ne.symm q3_5), (Ne.symm p3_6), (Ne.symm p4_5), (Ne.symm q4_6), (Ne.symm p5_6)]
                    · simp only [Graph.walk, and_true]
                      exact ⟨e0, e1, e2, e3, e4, e5⟩
                    · change [G.color (v0) (v1), G.color (v1) (v2), G.color (v2) (v3), G.color (v3) (v4), G.color (v4) (v5), G.color (v5) (v6)].Nodup
                      simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c0_1, c0_2, c0_3, c0_4, c0_5, c1_2, c1_3, c1_4, c1_5, c2_3, c2_4, c2_5, c3_4, c3_5, c4_5]

theorem no_nine_trace {side : V → Bool} (hb : G.Bipartite side) (hk : G.K23Free) (hno : ¬ G.HasSix)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : V) (hw : G.walk [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]) (hc : (G.pathColors [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]).Nodup) :
    False := by
  simp only [Graph.walk, and_true] at hw
  rcases hw with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩
  simp only [Graph.pathColors, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hc
  have c0_1 : G.color (v0) (v1) ≠ G.color (v1) (v2) := hc.1.1
  have c0_2 : G.color (v0) (v1) ≠ G.color (v2) (v3) := hc.1.2.1
  have c0_3 : G.color (v0) (v1) ≠ G.color (v3) (v4) := hc.1.2.2.1
  have c0_4 : G.color (v0) (v1) ≠ G.color (v4) (v5) := hc.1.2.2.2.1
  have c0_5 : G.color (v0) (v1) ≠ G.color (v5) (v6) := hc.1.2.2.2.2.1
  have c0_6 : G.color (v0) (v1) ≠ G.color (v6) (v7) := hc.1.2.2.2.2.2.1
  have c0_7 : G.color (v0) (v1) ≠ G.color (v7) (v8) := hc.1.2.2.2.2.2.2.1
  have c0_8 : G.color (v0) (v1) ≠ G.color (v8) (v9) := hc.1.2.2.2.2.2.2.2
  have c1_2 : G.color (v1) (v2) ≠ G.color (v2) (v3) := hc.2.1.1
  have c1_3 : G.color (v1) (v2) ≠ G.color (v3) (v4) := hc.2.1.2.1
  have c1_4 : G.color (v1) (v2) ≠ G.color (v4) (v5) := hc.2.1.2.2.1
  have c1_5 : G.color (v1) (v2) ≠ G.color (v5) (v6) := hc.2.1.2.2.2.1
  have c1_6 : G.color (v1) (v2) ≠ G.color (v6) (v7) := hc.2.1.2.2.2.2.1
  have c1_7 : G.color (v1) (v2) ≠ G.color (v7) (v8) := hc.2.1.2.2.2.2.2.1
  have c1_8 : G.color (v1) (v2) ≠ G.color (v8) (v9) := hc.2.1.2.2.2.2.2.2
  have c2_3 : G.color (v2) (v3) ≠ G.color (v3) (v4) := hc.2.2.1.1
  have c2_4 : G.color (v2) (v3) ≠ G.color (v4) (v5) := hc.2.2.1.2.1
  have c2_5 : G.color (v2) (v3) ≠ G.color (v5) (v6) := hc.2.2.1.2.2.1
  have c2_6 : G.color (v2) (v3) ≠ G.color (v6) (v7) := hc.2.2.1.2.2.2.1
  have c2_7 : G.color (v2) (v3) ≠ G.color (v7) (v8) := hc.2.2.1.2.2.2.2.1
  have c2_8 : G.color (v2) (v3) ≠ G.color (v8) (v9) := hc.2.2.1.2.2.2.2.2
  have c3_4 : G.color (v3) (v4) ≠ G.color (v4) (v5) := hc.2.2.2.1.1
  have c3_5 : G.color (v3) (v4) ≠ G.color (v5) (v6) := hc.2.2.2.1.2.1
  have c3_6 : G.color (v3) (v4) ≠ G.color (v6) (v7) := hc.2.2.2.1.2.2.1
  have c3_7 : G.color (v3) (v4) ≠ G.color (v7) (v8) := hc.2.2.2.1.2.2.2.1
  have c3_8 : G.color (v3) (v4) ≠ G.color (v8) (v9) := hc.2.2.2.1.2.2.2.2
  have c4_5 : G.color (v4) (v5) ≠ G.color (v5) (v6) := hc.2.2.2.2.1.1
  have c4_6 : G.color (v4) (v5) ≠ G.color (v6) (v7) := hc.2.2.2.2.1.2.1
  have c4_7 : G.color (v4) (v5) ≠ G.color (v7) (v8) := hc.2.2.2.2.1.2.2.1
  have c4_8 : G.color (v4) (v5) ≠ G.color (v8) (v9) := hc.2.2.2.2.1.2.2.2
  have c5_6 : G.color (v5) (v6) ≠ G.color (v6) (v7) := hc.2.2.2.2.2.1.1
  have c5_7 : G.color (v5) (v6) ≠ G.color (v7) (v8) := hc.2.2.2.2.2.1.2.1
  have c5_8 : G.color (v5) (v6) ≠ G.color (v8) (v9) := hc.2.2.2.2.2.1.2.2
  have c6_7 : G.color (v6) (v7) ≠ G.color (v7) (v8) := hc.2.2.2.2.2.2.1.1
  have c6_8 : G.color (v6) (v7) ≠ G.color (v8) (v9) := hc.2.2.2.2.2.2.1.2
  have c7_8 : G.color (v7) (v8) ≠ G.color (v8) (v9) := hc.2.2.2.2.2.2.2
  have s2 : side v0 = side v2 := G.bip2 hb e0 e1
  have s3 : side v1 = side v3 := G.bip2 hb e1 e2
  have s4 : side v0 = side v4 := s2.trans (G.bip2 hb e2 e3)
  have s5 : side v1 = side v5 := s3.trans (G.bip2 hb e3 e4)
  have s6 : side v0 = side v6 := s4.trans (G.bip2 hb e4 e5)
  have s7 : side v1 = side v7 := s5.trans (G.bip2 hb e5 e6)
  have s8 : side v0 = side v8 := s6.trans (G.bip2 hb e6 e7)
  have s9 : side v1 = side v9 := s7.trans (G.bip2 hb e7 e8)
  have p0_1 : v0 ≠ v1 := fun h => (hb e0) ((congrArg side h))
  have p0_3 : v0 ≠ v3 := fun h => (hb e0) (((congrArg side h)).trans s3.symm)
  have p0_5 : v0 ≠ v5 := fun h => (hb e0) (((congrArg side h)).trans s5.symm)
  have p0_7 : v0 ≠ v7 := fun h => (hb e0) (((congrArg side h)).trans s7.symm)
  have p0_9 : v0 ≠ v9 := fun h => (hb e0) (((congrArg side h)).trans s9.symm)
  have p1_2 : v1 ≠ v2 := fun h => (hb e0) (s2.trans (congrArg side h.symm))
  have p1_4 : v1 ≠ v4 := fun h => (hb e0) (s4.trans (congrArg side h.symm))
  have p1_6 : v1 ≠ v6 := fun h => (hb e0) (s6.trans (congrArg side h.symm))
  have p1_8 : v1 ≠ v8 := fun h => (hb e0) (s8.trans (congrArg side h.symm))
  have p2_3 : v2 ≠ v3 := fun h => (hb e0) ((s2.trans (congrArg side h)).trans s3.symm)
  have p2_5 : v2 ≠ v5 := fun h => (hb e0) ((s2.trans (congrArg side h)).trans s5.symm)
  have p2_7 : v2 ≠ v7 := fun h => (hb e0) ((s2.trans (congrArg side h)).trans s7.symm)
  have p2_9 : v2 ≠ v9 := fun h => (hb e0) ((s2.trans (congrArg side h)).trans s9.symm)
  have p3_4 : v3 ≠ v4 := fun h => (hb e0) ((s4.trans (congrArg side h.symm)).trans s3.symm)
  have p3_6 : v3 ≠ v6 := fun h => (hb e0) ((s6.trans (congrArg side h.symm)).trans s3.symm)
  have p3_8 : v3 ≠ v8 := fun h => (hb e0) ((s8.trans (congrArg side h.symm)).trans s3.symm)
  have p4_5 : v4 ≠ v5 := fun h => (hb e0) ((s4.trans (congrArg side h)).trans s5.symm)
  have p4_7 : v4 ≠ v7 := fun h => (hb e0) ((s4.trans (congrArg side h)).trans s7.symm)
  have p4_9 : v4 ≠ v9 := fun h => (hb e0) ((s4.trans (congrArg side h)).trans s9.symm)
  have p5_6 : v5 ≠ v6 := fun h => (hb e0) ((s6.trans (congrArg side h.symm)).trans s5.symm)
  have p5_8 : v5 ≠ v8 := fun h => (hb e0) ((s8.trans (congrArg side h.symm)).trans s5.symm)
  have p6_7 : v6 ≠ v7 := fun h => (hb e0) ((s6.trans (congrArg side h)).trans s7.symm)
  have p6_9 : v6 ≠ v9 := fun h => (hb e0) ((s6.trans (congrArg side h)).trans s9.symm)
  have p7_8 : v7 ≠ v8 := fun h => (hb e0) ((s8.trans (congrArg side h.symm)).trans s7.symm)
  have p8_9 : v8 ≠ v9 := fun h => (hb e0) ((s8.trans (congrArg side h)).trans s9.symm)
  by_cases eq2 : v0 = v2
  · subst v2
    exact (c0_1 (G.color_symm v0 v1))
  · have q0_2 := eq2
    by_cases eq3 : v1 = v3
    · subst v3
      exact (c1_2 (G.color_symm v1 v2))
    · have q1_3 := eq3
      by_cases eq4 : v0 = v4
      · subst v4
        by_cases eq5 : v1 = v5
        · subst v5
          exact (c0_4 rfl)
        · have q1_5 := eq5
          by_cases eq5 : v3 = v5
          · subst v5
            exact (c3_4 (G.color_symm v3 v0))
          · have q3_5 := eq5
            by_cases eq6 : v0 = v6
            · subst v6
              exact (c4_5 (G.color_symm v0 v5))
            · have q0_6 := eq6
              by_cases eq6 : v2 = v6
              · subst v6
                exact hk q0_2 q1_3 q1_5 q3_5 e0 (G.flip e3) e4 (G.flip e1) e2 (G.flip e5)
              · have q2_6 := eq6
                by_cases eq7 : v1 = v7
                · subst v7
                  by_cases eq8 : v0 = v8
                  · subst v8
                    exact (c0_7 (G.color_symm v0 v1))
                  · have q0_8 := eq8
                    by_cases eq8 : v2 = v8
                    · subst v8
                      exact (c1_7 rfl)
                    · have q2_8 := eq8
                      by_cases eq8 : v6 = v8
                      · subst v8
                        exact (c6_7 (G.color_symm v6 v1))
                      · have q6_8 := eq8
                        apply hno
                        refine ⟨[v2, v3, v0, v5, v6, v1, v8], rfl, ?_, ?_, ?_⟩
                        · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, p0_5, q0_6, q0_8, p1_2, q1_3, q1_5, p1_6, p1_8, p2_3, p2_5, q2_6, q2_8, q3_5, p3_6, p3_8, p5_6, p5_8, q6_8, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm p0_5), (Ne.symm q0_6), (Ne.symm q0_8), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm q1_5), (Ne.symm p1_6), (Ne.symm p1_8), (Ne.symm p2_3), (Ne.symm p2_5), (Ne.symm q2_6), (Ne.symm q2_8), (Ne.symm q3_5), (Ne.symm p3_6), (Ne.symm p3_8), (Ne.symm p5_6), (Ne.symm p5_8), (Ne.symm q6_8)]
                        · simp only [Graph.walk, and_true]
                          exact ⟨e2, e3, e4, e5, e6, e7⟩
                        · change [G.color (v2) (v3), G.color (v3) (v0), G.color (v0) (v5), G.color (v5) (v6), G.color (v6) (v1), G.color (v1) (v8)].Nodup
                          simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c2_3, c2_4, c2_5, c2_6, c2_7, c3_4, c3_5, c3_6, c3_7, c4_5, c4_6, c4_7, c5_6, c5_7, c6_7]
                · have q1_7 := eq7
                  by_cases eq7 : v3 = v7
                  · subst v7
                    by_cases eq8 : v0 = v8
                    · subst v8
                      exact (c3_7 rfl)
                    · have q0_8 := eq8
                      by_cases eq8 : v2 = v8
                      · subst v8
                        exact (c2_7 (G.color_symm v2 v3))
                      · have q2_8 := eq8
                        by_cases eq8 : v6 = v8
                        · subst v8
                          exact (c6_7 (G.color_symm v6 v3))
                        · have q6_8 := eq8
                          apply hno
                          refine ⟨[v2, v1, v0, v5, v6, v3, v8], rfl, ?_, ?_, ?_⟩
                          · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, p0_5, q0_6, q0_8, p1_2, q1_3, q1_5, p1_6, p1_8, p2_3, p2_5, q2_6, q2_8, q3_5, p3_6, p3_8, p5_6, p5_8, q6_8, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm p0_5), (Ne.symm q0_6), (Ne.symm q0_8), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm q1_5), (Ne.symm p1_6), (Ne.symm p1_8), (Ne.symm p2_3), (Ne.symm p2_5), (Ne.symm q2_6), (Ne.symm q2_8), (Ne.symm q3_5), (Ne.symm p3_6), (Ne.symm p3_8), (Ne.symm p5_6), (Ne.symm p5_8), (Ne.symm q6_8)]
                          · simp only [Graph.walk, and_true]
                            exact ⟨(G.flip e1), (G.flip e0), e4, e5, e6, e7⟩
                          · change [G.color (v2) (v1), G.color (v1) (v0), G.color (v0) (v5), G.color (v5) (v6), G.color (v6) (v3), G.color (v3) (v8)].Nodup
                            rw [G.color_symm v2 v1, G.color_symm v1 v0]
                            simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, (Ne.symm c0_1), c1_4, c1_5, c1_6, c1_7, c0_4, c0_5, c0_6, c0_7, c4_5, c4_6, c4_7, c5_6, c5_7, c6_7]
                  · have q3_7 := eq7
                    by_cases eq7 : v5 = v7
                    · subst v7
                      exact (c5_6 (G.color_symm v5 v6))
                    · have q5_7 := eq7
                      apply hno
                      refine ⟨[v1, v2, v3, v0, v5, v6, v7], rfl, ?_, ?_, ?_⟩
                      · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, p0_5, q0_6, p0_7, p1_2, q1_3, q1_5, p1_6, q1_7, p2_3, p2_5, q2_6, p2_7, q3_5, p3_6, q3_7, p5_6, q5_7, p6_7, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm p0_5), (Ne.symm q0_6), (Ne.symm p0_7), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm q1_5), (Ne.symm p1_6), (Ne.symm q1_7), (Ne.symm p2_3), (Ne.symm p2_5), (Ne.symm q2_6), (Ne.symm p2_7), (Ne.symm q3_5), (Ne.symm p3_6), (Ne.symm q3_7), (Ne.symm p5_6), (Ne.symm q5_7), (Ne.symm p6_7)]
                      · simp only [Graph.walk, and_true]
                        exact ⟨e1, e2, e3, e4, e5, e6⟩
                      · change [G.color (v1) (v2), G.color (v2) (v3), G.color (v3) (v0), G.color (v0) (v5), G.color (v5) (v6), G.color (v6) (v7)].Nodup
                        simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c1_2, c1_3, c1_4, c1_5, c1_6, c2_3, c2_4, c2_5, c2_6, c3_4, c3_5, c3_6, c4_5, c4_6, c5_6]
      · have q0_4 := eq4
        by_cases eq4 : v2 = v4
        · subst v4
          exact (c2_3 (G.color_symm v2 v3))
        · have q2_4 := eq4
          by_cases eq5 : v1 = v5
          · subst v5
            by_cases eq6 : v0 = v6
            · subst v6
              exact (c0_5 (G.color_symm v0 v1))
            · have q0_6 := eq6
              by_cases eq6 : v2 = v6
              · subst v6
                exact (c1_5 rfl)
              · have q2_6 := eq6
                by_cases eq6 : v4 = v6
                · subst v6
                  exact (c4_5 (G.color_symm v4 v1))
                · have q4_6 := eq6
                  by_cases eq7 : v1 = v7
                  · subst v7
                    exact (c5_6 (G.color_symm v1 v6))
                  · have q1_7 := eq7
                    by_cases eq7 : v3 = v7
                    · subst v7
                      exact hk q1_3 q2_4 q2_6 q4_6 e1 (G.flip e4) e5 (G.flip e2) e3 (G.flip e6)
                    · have q3_7 := eq7
                      by_cases eq8 : v0 = v8
                      · subst v8
                        apply hno
                        refine ⟨[v0, v7, v6, v1, v2, v3, v4], rfl, ?_, ?_, ?_⟩
                        · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, q0_6, p0_7, p1_2, q1_3, p1_4, p1_6, q1_7, p2_3, q2_4, q2_6, p2_7, p3_4, p3_6, q3_7, q4_6, p4_7, p6_7, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm q0_6), (Ne.symm p0_7), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm p1_6), (Ne.symm q1_7), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm q2_6), (Ne.symm p2_7), (Ne.symm p3_4), (Ne.symm p3_6), (Ne.symm q3_7), (Ne.symm q4_6), (Ne.symm p4_7), (Ne.symm p6_7)]
                        · simp only [Graph.walk, and_true]
                          exact ⟨(G.flip e7), (G.flip e6), (G.flip e5), e1, e2, e3⟩
                        · change [G.color (v0) (v7), G.color (v7) (v6), G.color (v6) (v1), G.color (v1) (v2), G.color (v2) (v3), G.color (v3) (v4)].Nodup
                          rw [G.color_symm v0 v7, G.color_symm v7 v6, G.color_symm v6 v1]
                          simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, (Ne.symm c6_7), (Ne.symm c5_7), (Ne.symm c1_7), (Ne.symm c2_7), (Ne.symm c3_7), (Ne.symm c5_6), (Ne.symm c1_6), (Ne.symm c2_6), (Ne.symm c3_6), (Ne.symm c1_5), (Ne.symm c2_5), (Ne.symm c3_5), c1_2, c1_3, c2_3]
                      · have q0_8 := eq8
                        by_cases eq8 : v2 = v8
                        · subst v8
                          apply hno
                          refine ⟨[v0, v1, v4, v3, v2, v7, v6], rfl, ?_, ?_, ?_⟩
                          · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, q0_6, p0_7, p1_2, q1_3, p1_4, p1_6, q1_7, p2_3, q2_4, q2_6, p2_7, p3_4, p3_6, q3_7, q4_6, p4_7, p6_7, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm q0_6), (Ne.symm p0_7), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm p1_6), (Ne.symm q1_7), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm q2_6), (Ne.symm p2_7), (Ne.symm p3_4), (Ne.symm p3_6), (Ne.symm q3_7), (Ne.symm q4_6), (Ne.symm p4_7), (Ne.symm p6_7)]
                          · simp only [Graph.walk, and_true]
                            exact ⟨e0, (G.flip e4), (G.flip e3), (G.flip e2), (G.flip e7), (G.flip e6)⟩
                          · change [G.color (v0) (v1), G.color (v1) (v4), G.color (v4) (v3), G.color (v3) (v2), G.color (v2) (v7), G.color (v7) (v6)].Nodup
                            rw [G.color_symm v1 v4, G.color_symm v4 v3, G.color_symm v3 v2, G.color_symm v2 v7, G.color_symm v7 v6]
                            simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c0_4, c0_3, c0_2, c0_7, c0_6, (Ne.symm c3_4), (Ne.symm c2_4), c4_7, c4_6, (Ne.symm c2_3), c3_7, c3_6, c2_7, c2_6, (Ne.symm c6_7)]
                        · have q2_8 := eq8
                          by_cases eq8 : v4 = v8
                          · subst v8
                            apply hno
                            refine ⟨[v0, v1, v2, v3, v4, v7, v6], rfl, ?_, ?_, ?_⟩
                            · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, q0_6, p0_7, p1_2, q1_3, p1_4, p1_6, q1_7, p2_3, q2_4, q2_6, p2_7, p3_4, p3_6, q3_7, q4_6, p4_7, p6_7, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm q0_6), (Ne.symm p0_7), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm p1_6), (Ne.symm q1_7), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm q2_6), (Ne.symm p2_7), (Ne.symm p3_4), (Ne.symm p3_6), (Ne.symm q3_7), (Ne.symm q4_6), (Ne.symm p4_7), (Ne.symm p6_7)]
                            · simp only [Graph.walk, and_true]
                              exact ⟨e0, e1, e2, e3, (G.flip e7), (G.flip e6)⟩
                            · change [G.color (v0) (v1), G.color (v1) (v2), G.color (v2) (v3), G.color (v3) (v4), G.color (v4) (v7), G.color (v7) (v6)].Nodup
                              rw [G.color_symm v4 v7, G.color_symm v7 v6]
                              simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c0_1, c0_2, c0_3, c0_7, c0_6, c1_2, c1_3, c1_7, c1_6, c2_3, c2_7, c2_6, c3_7, c3_6, (Ne.symm c6_7)]
                          · have q4_8 := eq8
                            by_cases eq8 : v6 = v8
                            · subst v8
                              exact (c6_7 (G.color_symm v6 v7))
                            · have q6_8 := eq8
                              apply hno
                              refine ⟨[v2, v3, v4, v1, v6, v7, v8], rfl, ?_, ?_, ?_⟩
                              · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, q0_6, p0_7, q0_8, p1_2, q1_3, p1_4, p1_6, q1_7, p1_8, p2_3, q2_4, q2_6, p2_7, q2_8, p3_4, p3_6, q3_7, p3_8, q4_6, p4_7, q4_8, p6_7, q6_8, p7_8, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm q0_6), (Ne.symm p0_7), (Ne.symm q0_8), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm p1_6), (Ne.symm q1_7), (Ne.symm p1_8), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm q2_6), (Ne.symm p2_7), (Ne.symm q2_8), (Ne.symm p3_4), (Ne.symm p3_6), (Ne.symm q3_7), (Ne.symm p3_8), (Ne.symm q4_6), (Ne.symm p4_7), (Ne.symm q4_8), (Ne.symm p6_7), (Ne.symm q6_8), (Ne.symm p7_8)]
                              · simp only [Graph.walk, and_true]
                                exact ⟨e2, e3, e4, e5, e6, e7⟩
                              · change [G.color (v2) (v3), G.color (v3) (v4), G.color (v4) (v1), G.color (v1) (v6), G.color (v6) (v7), G.color (v7) (v8)].Nodup
                                simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c2_3, c2_4, c2_5, c2_6, c2_7, c3_4, c3_5, c3_6, c3_7, c4_5, c4_6, c4_7, c5_6, c5_7, c6_7]
          · have q1_5 := eq5
            by_cases eq5 : v3 = v5
            · subst v5
              exact (c3_4 (G.color_symm v3 v4))
            · have q3_5 := eq5
              by_cases eq6 : v0 = v6
              · subst v6
                by_cases eq7 : v1 = v7
                · subst v7
                  exact (c0_6 rfl)
                · have q1_7 := eq7
                  by_cases eq7 : v3 = v7
                  · subst v7
                    by_cases eq8 : v0 = v8
                    · subst v8
                      exact (c6_7 (G.color_symm v0 v3))
                    · have q0_8 := eq8
                      by_cases eq8 : v2 = v8
                      · subst v8
                        exact (c2_7 (G.color_symm v2 v3))
                      · have q2_8 := eq8
                        by_cases eq8 : v4 = v8
                        · subst v8
                          exact (c3_7 rfl)
                        · have q4_8 := eq8
                          apply hno
                          refine ⟨[v2, v1, v0, v5, v4, v3, v8], rfl, ?_, ?_, ?_⟩
                          · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, p0_5, q0_8, p1_2, q1_3, p1_4, q1_5, p1_8, p2_3, q2_4, p2_5, q2_8, p3_4, q3_5, p3_8, p4_5, q4_8, p5_8, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm p0_5), (Ne.symm q0_8), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm q1_5), (Ne.symm p1_8), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm p2_5), (Ne.symm q2_8), (Ne.symm p3_4), (Ne.symm q3_5), (Ne.symm p3_8), (Ne.symm p4_5), (Ne.symm q4_8), (Ne.symm p5_8)]
                          · simp only [Graph.walk, and_true]
                            exact ⟨(G.flip e1), (G.flip e0), (G.flip e5), (G.flip e4), (G.flip e3), e7⟩
                          · change [G.color (v2) (v1), G.color (v1) (v0), G.color (v0) (v5), G.color (v5) (v4), G.color (v4) (v3), G.color (v3) (v8)].Nodup
                            rw [G.color_symm v2 v1, G.color_symm v1 v0, G.color_symm v0 v5, G.color_symm v5 v4, G.color_symm v4 v3]
                            simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, (Ne.symm c0_1), c1_5, c1_4, c1_3, c1_7, c0_5, c0_4, c0_3, c0_7, (Ne.symm c4_5), (Ne.symm c3_5), c5_7, (Ne.symm c3_4), c4_7, c3_7]
                  · have q3_7 := eq7
                    by_cases eq7 : v5 = v7
                    · subst v7
                      exact (c5_6 (G.color_symm v5 v0))
                    · have q5_7 := eq7
                      apply hno
                      refine ⟨[v1, v2, v3, v4, v5, v0, v7], rfl, ?_, ?_, ?_⟩
                      · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, p0_5, p0_7, p1_2, q1_3, p1_4, q1_5, q1_7, p2_3, q2_4, p2_5, p2_7, p3_4, q3_5, q3_7, p4_5, p4_7, q5_7, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm p0_5), (Ne.symm p0_7), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm q1_5), (Ne.symm q1_7), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm p2_5), (Ne.symm p2_7), (Ne.symm p3_4), (Ne.symm q3_5), (Ne.symm q3_7), (Ne.symm p4_5), (Ne.symm p4_7), (Ne.symm q5_7)]
                      · simp only [Graph.walk, and_true]
                        exact ⟨e1, e2, e3, e4, e5, e6⟩
                      · change [G.color (v1) (v2), G.color (v2) (v3), G.color (v3) (v4), G.color (v4) (v5), G.color (v5) (v0), G.color (v0) (v7)].Nodup
                        simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c1_2, c1_3, c1_4, c1_5, c1_6, c2_3, c2_4, c2_5, c2_6, c3_4, c3_5, c3_6, c4_5, c4_6, c5_6]
              · have q0_6 := eq6
                by_cases eq6 : v2 = v6
                · subst v6
                  by_cases eq7 : v1 = v7
                  · subst v7
                    exact (c1_6 (G.color_symm v1 v2))
                  · have q1_7 := eq7
                    by_cases eq7 : v3 = v7
                    · subst v7
                      exact (c2_6 rfl)
                    · have q3_7 := eq7
                      by_cases eq7 : v5 = v7
                      · subst v7
                        exact (c5_6 (G.color_symm v5 v2))
                      · have q5_7 := eq7
                        by_cases eq8 : v0 = v8
                        · subst v8
                          apply hno
                          refine ⟨[v1, v0, v7, v2, v3, v4, v5], rfl, ?_, ?_, ?_⟩
                          · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, p0_5, p0_7, p1_2, q1_3, p1_4, q1_5, q1_7, p2_3, q2_4, p2_5, p2_7, p3_4, q3_5, q3_7, p4_5, p4_7, q5_7, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm p0_5), (Ne.symm p0_7), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm q1_5), (Ne.symm q1_7), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm p2_5), (Ne.symm p2_7), (Ne.symm p3_4), (Ne.symm q3_5), (Ne.symm q3_7), (Ne.symm p4_5), (Ne.symm p4_7), (Ne.symm q5_7)]
                          · simp only [Graph.walk, and_true]
                            exact ⟨(G.flip e0), (G.flip e7), (G.flip e6), e2, e3, e4⟩
                          · change [G.color (v1) (v0), G.color (v0) (v7), G.color (v7) (v2), G.color (v2) (v3), G.color (v3) (v4), G.color (v4) (v5)].Nodup
                            rw [G.color_symm v1 v0, G.color_symm v0 v7, G.color_symm v7 v2]
                            simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c0_7, c0_6, c0_2, c0_3, c0_4, (Ne.symm c6_7), (Ne.symm c2_7), (Ne.symm c3_7), (Ne.symm c4_7), (Ne.symm c2_6), (Ne.symm c3_6), (Ne.symm c4_6), c2_3, c2_4, c3_4]
                        · have q0_8 := eq8
                          by_cases eq8 : v2 = v8
                          · subst v8
                            exact (c6_7 (G.color_symm v2 v7))
                          · have q2_8 := eq8
                            by_cases eq8 : v4 = v8
                            · subst v8
                              exact hk q2_4 q3_5 q3_7 q5_7 e2 (G.flip e5) e6 (G.flip e3) e4 (G.flip e7)
                            · have q4_8 := eq8
                              by_cases eq9 : v1 = v9
                              · subst v9
                                apply hno
                                refine ⟨[v0, v1, v8, v7, v2, v3, v4], rfl, ?_, ?_, ?_⟩
                                · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, p0_5, p0_7, q0_8, p1_2, q1_3, p1_4, q1_5, q1_7, p1_8, p2_3, q2_4, p2_5, p2_7, q2_8, p3_4, q3_5, q3_7, p3_8, p4_5, p4_7, q4_8, q5_7, p5_8, p7_8, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm p0_5), (Ne.symm p0_7), (Ne.symm q0_8), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm q1_5), (Ne.symm q1_7), (Ne.symm p1_8), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm p2_5), (Ne.symm p2_7), (Ne.symm q2_8), (Ne.symm p3_4), (Ne.symm q3_5), (Ne.symm q3_7), (Ne.symm p3_8), (Ne.symm p4_5), (Ne.symm p4_7), (Ne.symm q4_8), (Ne.symm q5_7), (Ne.symm p5_8), (Ne.symm p7_8)]
                                · simp only [Graph.walk, and_true]
                                  exact ⟨e0, (G.flip e8), (G.flip e7), (G.flip e6), e2, e3⟩
                                · change [G.color (v0) (v1), G.color (v1) (v8), G.color (v8) (v7), G.color (v7) (v2), G.color (v2) (v3), G.color (v3) (v4)].Nodup
                                  rw [G.color_symm v1 v8, G.color_symm v8 v7, G.color_symm v7 v2]
                                  simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c0_8, c0_7, c0_6, c0_2, c0_3, (Ne.symm c7_8), (Ne.symm c6_8), (Ne.symm c2_8), (Ne.symm c3_8), (Ne.symm c6_7), (Ne.symm c2_7), (Ne.symm c3_7), (Ne.symm c2_6), (Ne.symm c3_6), c2_3]
                              · have q1_9 := eq9
                                by_cases eq9 : v3 = v9
                                · subst v9
                                  apply hno
                                  refine ⟨[v0, v1, v2, v5, v4, v3, v8], rfl, ?_, ?_, ?_⟩
                                  · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, p0_5, p0_7, q0_8, p1_2, q1_3, p1_4, q1_5, q1_7, p1_8, p2_3, q2_4, p2_5, p2_7, q2_8, p3_4, q3_5, q3_7, p3_8, p4_5, p4_7, q4_8, q5_7, p5_8, p7_8, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm p0_5), (Ne.symm p0_7), (Ne.symm q0_8), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm q1_5), (Ne.symm q1_7), (Ne.symm p1_8), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm p2_5), (Ne.symm p2_7), (Ne.symm q2_8), (Ne.symm p3_4), (Ne.symm q3_5), (Ne.symm q3_7), (Ne.symm p3_8), (Ne.symm p4_5), (Ne.symm p4_7), (Ne.symm q4_8), (Ne.symm q5_7), (Ne.symm p5_8), (Ne.symm p7_8)]
                                  · simp only [Graph.walk, and_true]
                                    exact ⟨e0, e1, (G.flip e5), (G.flip e4), (G.flip e3), (G.flip e8)⟩
                                  · change [G.color (v0) (v1), G.color (v1) (v2), G.color (v2) (v5), G.color (v5) (v4), G.color (v4) (v3), G.color (v3) (v8)].Nodup
                                    rw [G.color_symm v2 v5, G.color_symm v5 v4, G.color_symm v4 v3, G.color_symm v3 v8]
                                    simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c0_1, c0_5, c0_4, c0_3, c0_8, c1_5, c1_4, c1_3, c1_8, (Ne.symm c4_5), (Ne.symm c3_5), c5_8, (Ne.symm c3_4), c4_8, c3_8]
                                · have q3_9 := eq9
                                  by_cases eq9 : v5 = v9
                                  · subst v9
                                    apply hno
                                    refine ⟨[v0, v1, v2, v3, v4, v5, v8], rfl, ?_, ?_, ?_⟩
                                    · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, p0_5, p0_7, q0_8, p1_2, q1_3, p1_4, q1_5, q1_7, p1_8, p2_3, q2_4, p2_5, p2_7, q2_8, p3_4, q3_5, q3_7, p3_8, p4_5, p4_7, q4_8, q5_7, p5_8, p7_8, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm p0_5), (Ne.symm p0_7), (Ne.symm q0_8), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm q1_5), (Ne.symm q1_7), (Ne.symm p1_8), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm p2_5), (Ne.symm p2_7), (Ne.symm q2_8), (Ne.symm p3_4), (Ne.symm q3_5), (Ne.symm q3_7), (Ne.symm p3_8), (Ne.symm p4_5), (Ne.symm p4_7), (Ne.symm q4_8), (Ne.symm q5_7), (Ne.symm p5_8), (Ne.symm p7_8)]
                                    · simp only [Graph.walk, and_true]
                                      exact ⟨e0, e1, e2, e3, e4, (G.flip e8)⟩
                                    · change [G.color (v0) (v1), G.color (v1) (v2), G.color (v2) (v3), G.color (v3) (v4), G.color (v4) (v5), G.color (v5) (v8)].Nodup
                                      rw [G.color_symm v5 v8]
                                      simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c0_1, c0_2, c0_3, c0_4, c0_8, c1_2, c1_3, c1_4, c1_8, c2_3, c2_4, c2_8, c3_4, c3_8, c4_8]
                                  · have q5_9 := eq9
                                    by_cases eq9 : v7 = v9
                                    · subst v9
                                      exact (c7_8 (G.color_symm v7 v8))
                                    · have q7_9 := eq9
                                      apply hno
                                      refine ⟨[v3, v4, v5, v2, v7, v8, v9], rfl, ?_, ?_, ?_⟩
                                      · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, p0_5, p0_7, q0_8, p0_9, p1_2, q1_3, p1_4, q1_5, q1_7, p1_8, q1_9, p2_3, q2_4, p2_5, p2_7, q2_8, p2_9, p3_4, q3_5, q3_7, p3_8, q3_9, p4_5, p4_7, q4_8, p4_9, q5_7, p5_8, q5_9, p7_8, q7_9, p8_9, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm p0_5), (Ne.symm p0_7), (Ne.symm q0_8), (Ne.symm p0_9), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm q1_5), (Ne.symm q1_7), (Ne.symm p1_8), (Ne.symm q1_9), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm p2_5), (Ne.symm p2_7), (Ne.symm q2_8), (Ne.symm p2_9), (Ne.symm p3_4), (Ne.symm q3_5), (Ne.symm q3_7), (Ne.symm p3_8), (Ne.symm q3_9), (Ne.symm p4_5), (Ne.symm p4_7), (Ne.symm q4_8), (Ne.symm p4_9), (Ne.symm q5_7), (Ne.symm p5_8), (Ne.symm q5_9), (Ne.symm p7_8), (Ne.symm q7_9), (Ne.symm p8_9)]
                                      · simp only [Graph.walk, and_true]
                                        exact ⟨e3, e4, e5, e6, e7, e8⟩
                                      · change [G.color (v3) (v4), G.color (v4) (v5), G.color (v5) (v2), G.color (v2) (v7), G.color (v7) (v8), G.color (v8) (v9)].Nodup
                                        simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c3_4, c3_5, c3_6, c3_7, c3_8, c4_5, c4_6, c4_7, c4_8, c5_6, c5_7, c5_8, c6_7, c6_8, c7_8]
                · have q2_6 := eq6
                  by_cases eq6 : v4 = v6
                  · subst v6
                    exact (c4_5 (G.color_symm v4 v5))
                  · have q4_6 := eq6
                    apply hno
                    refine ⟨[v0, v1, v2, v3, v4, v5, v6], rfl, ?_, ?_, ?_⟩
                    · simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, p0_1, q0_2, p0_3, q0_4, p0_5, q0_6, p1_2, q1_3, p1_4, q1_5, p1_6, p2_3, q2_4, p2_5, q2_6, p3_4, q3_5, p3_6, p4_5, q4_6, p5_6, (Ne.symm p0_1), (Ne.symm q0_2), (Ne.symm p0_3), (Ne.symm q0_4), (Ne.symm p0_5), (Ne.symm q0_6), (Ne.symm p1_2), (Ne.symm q1_3), (Ne.symm p1_4), (Ne.symm q1_5), (Ne.symm p1_6), (Ne.symm p2_3), (Ne.symm q2_4), (Ne.symm p2_5), (Ne.symm q2_6), (Ne.symm p3_4), (Ne.symm q3_5), (Ne.symm p3_6), (Ne.symm p4_5), (Ne.symm q4_6), (Ne.symm p5_6)]
                    · simp only [Graph.walk, and_true]
                      exact ⟨e0, e1, e2, e3, e4, e5⟩
                    · change [G.color (v0) (v1), G.color (v1) (v2), G.color (v2) (v3), G.color (v3) (v4), G.color (v4) (v5), G.color (v5) (v6)].Nodup
                      simp [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, c0_1, c0_2, c0_3, c0_4, c0_5, c1_2, c1_3, c1_4, c1_5, c2_3, c2_4, c2_5, c3_4, c3_5, c4_5]


/-- Arbitrary-list version of the eight-step trace classification. -/
theorem rainbow_eight_trace_shape {side : V → Bool}
    (hb : G.Bipartite side) (hk : G.K23Free) (hno : ¬ G.HasSix)
    (p : List V) (len : p.length = 9) (hw : G.walk p) (hc : (G.pathColors p).Nodup) :
    ∃ (v0 v1 v2 v3 v4 v5 v7 v8 : V),
      p = [v0,v1,v2,v3,v4,v5,v2,v7,v8] ∧ [v0,v1,v2,v3,v4,v5,v7,v8].Nodup := by
  rcases p with _ | ⟨v0,p⟩
  · simp at len
  rcases p with _ | ⟨v1,p⟩
  · simp at len
  rcases p with _ | ⟨v2,p⟩
  · simp at len
  rcases p with _ | ⟨v3,p⟩
  · simp at len
  rcases p with _ | ⟨v4,p⟩
  · simp at len
  rcases p with _ | ⟨v5,p⟩
  · simp at len
  rcases p with _ | ⟨v6,p⟩
  · simp at len
  rcases p with _ | ⟨v7,p⟩
  · simp at len
  rcases p with _ | ⟨v8,p⟩
  · simp at len
  have nil : p = [] := by
    cases p with
    | nil => rfl
    | cons h t =>
      simp only [List.length_cons] at len
      omega
  subst p
  obtain ⟨he,hd⟩ := G.eight_trace_shape hb hk hno v0 v1 v2 v3 v4 v5 v6 v7 v8 hw hc
  subst v6
  exact ⟨v0,v1,v2,v3,v4,v5,v7,v8,rfl,hd⟩

/-- At most eight steps: any longer trail has a forbidden nine-step prefix. -/
theorem rainbow_trail_length_le_eight {side : V → Bool}
    (hb : G.Bipartite side) (hk : G.K23Free) (hno : ¬ G.HasSix)
    (p : List V) (hw : G.walk p) (hc : (G.pathColors p).Nodup) : p.length ≤ 9 := by
  apply Nat.le_of_lt_succ
  apply G.rainbow_walk_bound 10 (p := p) (hw := hw) (hc := hc)
  intro p len hw hc
  rcases p with _ | ⟨v0,p⟩
  · simp at len
  rcases p with _ | ⟨v1,p⟩
  · simp at len
  rcases p with _ | ⟨v2,p⟩
  · simp at len
  rcases p with _ | ⟨v3,p⟩
  · simp at len
  rcases p with _ | ⟨v4,p⟩
  · simp at len
  rcases p with _ | ⟨v5,p⟩
  · simp at len
  rcases p with _ | ⟨v6,p⟩
  · simp at len
  rcases p with _ | ⟨v7,p⟩
  · simp at len
  rcases p with _ | ⟨v8,p⟩
  · simp at len
  rcases p with _ | ⟨v9,p⟩
  · simp at len
  have nil : p = [] := by
    cases p with
    | nil => rfl
    | cons h t =>
      simp only [List.length_cons] at len
      omega
  subst p
  exact G.no_nine_trace hb hk hno v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hw hc

end RainbowSix.Graph


