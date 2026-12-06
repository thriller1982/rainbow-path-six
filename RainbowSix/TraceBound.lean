import RainbowSix.Topology
import RainbowSix.Eight
import RainbowSix.Theta

namespace RainbowSix
namespace Graph

variable {V : Type} (G : Graph V)

/-- Pure structure and actual adjacency suffice to remove the eight-step case
from a minimum-degree-four graph in the ambient cube class. -/
theorem four_core_trail_le_seven {side : V → Bool}
    (bi : G.Bipartite side) (k23 : G.K23Free) (proper : G.Proper)
    (noSix : ¬ G.HasSix) (deg4 : ∀ v ∈ G.vertices, 4 ≤ G.deg v)
    (p : List V) (w : G.walk p) (colors : (G.pathColors p).Nodup) :
    p.length ≤ 8 := by
  have none9 (r : List V) (len : r.length = 9) (wr : G.walk r)
      (cr : (G.pathColors r).Nodup) : False := by
    obtain ⟨wv,u,a,b,c,d,t,z,h,nd⟩ := G.rainbow_eight_trace_shape bi k23 noSix r len wr cr
    subst r
    have supp := G.eight_support_of_named_trace nd wr cr
    exact noSix (G.eight_support_hasSix supp proper bi k23
      (deg4 wv (G.ends supp.uw).2) (deg4 z (G.ends supp.pz).2)
      (deg4 c (G.ends supp.bc).2))
  have h := G.rainbow_walk_bound 9 none9 p w colors
  omega

private theorem four_core_named_seven_trace_shape {side : V → Bool}
    (bi : G.Bipartite side) (k23 : G.K23Free) (proper : G.Proper)
    (noSix : ¬ G.HasSix) (deg4 : ∀ v ∈ G.vertices, 4 ≤ G.deg v)
    (v0 v1 v2 v3 v4 v5 v6 v7 : V)
    (w : G.walk [v0,v1,v2,v3,v4,v5,v6,v7])
    (colors : (G.pathColors [v0,v1,v2,v3,v4,v5,v6,v7]).Nodup) :
    ∃ (wt u a b c d z : V),
      ([v0,v1,v2,v3,v4,v5,v6,v7] = [wt,u,a,b,c,d,a,z] ∨
       [v0,v1,v2,v3,v4,v5,v6,v7] = [z,a,d,c,b,a,u,wt]) ∧
       [wt,u,a,b,c,d,z].Nodup := by
  classical
  obtain H := G.seven_trace_shapes bi k23 noSix v0 v1 v2 v3 v4 v5 v6 v7 w colors
  rcases H with ⟨h0,h7,hn⟩ | ⟨h0,h7,hn⟩ | ⟨h1,hn⟩ | ⟨h0,h7,hn⟩ | ⟨h2,hn⟩
  · subst v4
    subst v7
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,_⟩ := w
    have nd : [v0,v1,v3,v2,v5,v6].Nodup := by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn ⊢
      simp_all [ne_comm]
    have cols : [G.color v0 v1,G.color v0 v3,G.color v3 v2,G.color v2 v1,
        G.color v0 v5,G.color v5 v6,G.color v6 v1].Nodup := by
      simp only [Graph.pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
        G.color_symm v0 v3,G.color_symm v3 v2,G.color_symm v2 v1] at colors ⊢
      simp_all [ne_comm]
    exact (noSix (G.hasSix_of_rainbow_theta proper bi k23 v0 v1 v3 v2 v5 v6 nd
      e0 (G.flip e3) (G.flip e2) (G.flip e1) e4 e5 e6 cols
      (deg4 v3 (G.ends e3).1) (deg4 v5 (G.ends e4).2))).elim
  · subst v4
    subst v7
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,_⟩ := w
    have nd : [v0,v3,v1,v2,v5,v6].Nodup := by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn ⊢
      simp_all [ne_comm]
    have cols : [G.color v0 v3,G.color v0 v1,G.color v1 v2,G.color v2 v3,
        G.color v0 v5,G.color v5 v6,G.color v6 v3].Nodup := by
      simp only [Graph.pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
        G.color_symm v0 v3] at colors ⊢
      simp_all [ne_comm]
    exact (noSix (G.hasSix_of_rainbow_theta proper bi k23 v0 v3 v1 v2 v5 v6 nd
      (G.flip e3) e0 e1 e2 e4 e5 e6 cols
      (deg4 v1 (G.ends e0).2) (deg4 v5 (G.ends e4).2))).elim
  · subst v5
    refine ⟨v7,v6,v1,v4,v3,v2,v0,Or.inr rfl,?_⟩
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn ⊢
    simp_all [ne_comm]
  · subst v6
    subst v7
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,_⟩ := w
    have nd : [v0,v3,v1,v2,v5,v4].Nodup := by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn ⊢
      simp_all [ne_comm]
    have cols : [G.color v0 v3,G.color v0 v1,G.color v1 v2,G.color v2 v3,
        G.color v0 v5,G.color v5 v4,G.color v4 v3].Nodup := by
      simp only [Graph.pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
        G.color_symm v0 v5,G.color_symm v5 v4,G.color_symm v4 v3] at colors ⊢
      simp_all [ne_comm]
    exact (noSix (G.hasSix_of_rainbow_theta proper bi k23 v0 v3 v1 v2 v5 v4 nd
      e6 e0 e1 e2 (G.flip e5) (G.flip e4) (G.flip e3) cols
      (deg4 v1 (G.ends e0).2) (deg4 v5 (G.ends e5).1))).elim
  · subst v6
    exact ⟨v0,v1,v2,v3,v4,v5,v7,Or.inl rfl,hn⟩

/-- The seven-edge shape in the minimum-degree-four case: the rainbow theta
cases are ruled out, leaving only a square with two tails at a common root. -/
theorem four_core_seven_trace_shape {side : V → Bool}
    (bi : G.Bipartite side) (k23 : G.K23Free) (proper : G.Proper)
    (noSix : ¬ G.HasSix) (deg4 : ∀ v ∈ G.vertices, 4 ≤ G.deg v)
    (p : List V) (len : p.length = 8) (w : G.walk p) (colors : (G.pathColors p).Nodup) :
    ∃ (wt u a b c d z : V),
      (p = [wt,u,a,b,c,d,a,z] ∨ p = [z,a,d,c,b,a,u,wt]) ∧
      [wt,u,a,b,c,d,z].Nodup := by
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
  have nil : p = [] := by
    cases p with
    | nil => rfl
    | cons h t =>
      simp only [List.length_cons] at len
      omega
  subst p
  exact G.four_core_named_seven_trace_shape bi k23 proper noSix deg4 v0 v1 v2 v3 v4 v5 v6 v7 w colors

theorem reverse_named_seven {wt u a b c d z : V}
    (walk : G.walk [z,a,d,c,b,a,u,wt])
    (rainbow : (G.pathColors [z,a,d,c,b,a,u,wt]).Nodup) :
    G.walk [wt,u,a,b,c,d,a,z] ∧ (G.pathColors [wt,u,a,b,c,d,a,z]).Nodup := by
  obtain ⟨za,ad,dc,cb,ba,au,uw,_⟩ := walk
  refine ⟨⟨G.flip uw,G.flip au,G.flip ba,G.flip cb,G.flip dc,G.flip ad,G.flip za,trivial⟩,?_⟩
  simp only [Graph.pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    G.color_symm wt u,G.color_symm u a,G.color_symm a b,G.color_symm b c,
    G.color_symm c d,G.color_symm d a,G.color_symm a z] at rainbow ⊢
  simp_all [ne_comm]

end Graph
end RainbowSix