import RainbowSix.Eight
import RainbowSix.Paths
import RainbowSix.Theta

namespace RainbowSix
namespace Graph

variable {V : Type} (G : Graph V)

/-- The seven-edge support used in the accounting argument. -/
structure SevenSupport (G : Graph V) (a b c d u w z : V) : Prop where
  verts : [a,b,c,d,u,w,z].Nodup
  ab : G.adj a b = true
  bc : G.adj b c = true
  cd : G.adj c d = true
  da : G.adj d a = true
  au : G.adj a u = true
  uw : G.adj u w = true
  az : G.adj a z = true
  cols : [G.color a b,G.color b c,G.color c d,G.color d a,
          G.color a u,G.color u w,G.color a z].Nodup

/-- Two squares sharing their common edge, with the other four vertices distinct
and all seven edge colors distinct. This is a witness, not a host hypothesis. -/
def HasTheta (G : Graph V) : Prop :=
  ∃ a b c d u w, [a,b,c,d,u,w].Nodup ∧
    G.walk [a,b,c,d,a,u,w,b] ∧ (G.pathColors [a,b,c,d,a,u,w,b]).Nodup

/-- Reflect the square, leaving the two tails fixed. -/
theorem SevenSupport.reflect {a b c d u w z : V} (S : G.SevenSupport a b c d u w z) :
    G.SevenSupport a d c b u w z := by
  have hn := S.verts
  have hc := S.cols
  refine ⟨?_,G.flip S.da,G.flip S.cd,G.flip S.bc,G.flip S.ab,S.au,S.uw,S.az,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn ⊢
    simp_all [ne_comm]
  · simp only [G.color_symm a d,G.color_symm d c,G.color_symm c b,G.color_symm b a,
        List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hc ⊢
    simp_all [ne_comm]

private theorem contact_palette {a b c d u w z : V}
    (P : G.Proper) (H : ¬ G.HasSix) (ht : ¬ G.HasTheta)
    (S : G.SevenSupport a b c d u w z) (hw : G.adj w b = true) :
    G.color w b = G.color a u ∨ G.color w b = G.color c d := by
  have hv := S.verts
  have hc := S.cols
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hv hc
  by_cases eA : G.color w b = G.color a u
  · exact Or.inl eA
  by_cases e3 : G.color w b = G.color c d
  · exact Or.inr e3
  have nb1 : G.color w b ≠ G.color a b := by
    intro eq
    have e : w = a := P (G.flip hw) (G.flip S.ab)
      (by simpa only [G.color_symm b w,G.color_symm b a] using eq)
    simp_all
  have nb2 : G.color w b ≠ G.color b c := by
    intro eq
    have e : w = c := P (G.flip hw) S.bc (by simpa only [G.color_symm b w] using eq)
    simp_all
  have nB : G.color w b ≠ G.color u w := by
    intro eq
    have e : b = u := P hw (G.flip S.uw) (by simpa only [G.color_symm w u] using eq)
    simp_all
  by_cases e4 : G.color w b = G.color d a
  · exfalso
    apply H
    refine ⟨[z,a,u,w,b,c,d], rfl, ?_, ?_, ?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
      simp_all [ne_comm]
    · exact ⟨G.flip S.az,S.au,S.uw,hw,S.bc,S.cd,trivial⟩
    · simp only [pathColors,G.color_symm z a,e4,List.nodup_cons,List.mem_cons,List.not_mem_nil,
          or_false,not_or]
      simp_all [ne_comm]
  · exfalso
    apply ht
    refine ⟨a,b,c,d,u,w,?_,?_,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
      simp_all [ne_comm]
    · exact ⟨S.ab,S.bc,S.cd,S.da,S.au,S.uw,hw,trivial⟩
    · simp only [pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
      simp_all [ne_comm]

private theorem seven_arc_one {a b c d u w z : V} (S : G.SevenSupport a b c d u w z) :
    G.RainbowPath [w,u,a,b,c,d] := by
  refine ⟨?_,⟨G.flip S.uw,G.flip S.au,S.ab,S.bc,S.cd,trivial⟩,?_⟩
  · have hv := S.verts
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hv ⊢
    simp_all [ne_comm]
  · have hc := S.cols
    simp only [pathColors,G.color_symm w u,G.color_symm u a,
        List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hc ⊢
    simp_all [ne_comm]

private theorem seven_arc_two {a b c d u w z : V} (S : G.SevenSupport a b c d u w z) :
    G.RainbowPath [w,u,a,d,c,b] := by
  refine ⟨?_,⟨G.flip S.uw,G.flip S.au,G.flip S.da,G.flip S.cd,G.flip S.bc,trivial⟩,?_⟩
  · have hv := S.verts
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hv ⊢
    simp_all [ne_comm]
  · have hc := S.cols
    simp only [pathColors,G.color_symm w u,G.color_symm u a,G.color_symm a d,
        G.color_symm d c,G.color_symm c b,
        List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hc ⊢
    simp_all [ne_comm]

set_option maxHeartbeats 1200000 in
/-- Every incident color at the long tail is one of these four. -/
theorem seven_tail_color {side : V → Bool} (bi : G.Bipartite side)
    (P : G.Proper) (H : ¬ G.HasSix) (ht : ¬ G.HasTheta)
    {a b c d u w z x : V}
    (S : G.SevenSupport a b c d u w z) (hx : G.adj w x = true) :
    G.color w x ∈ [G.color a u,G.color u w,G.color b c,G.color c d] := by
  by_cases hu : x = u
  · subst x; simp [G.color_symm w u]
  by_cases hb : x = b
  · subst x
    rcases contact_palette G P H ht S hx with h|h <;> simp [h]
  by_cases hd : x = d
  · subst x
    have r := SevenSupport.reflect G S
    have rr := contact_palette G P H ht r hx
    rw [G.color_symm c b] at rr
    rcases rr with h|h <;> simp [h]
  have hw : x ≠ w := Ne.symm (G.ne_of_adj hx)
  have sa : side w = side a := (G.bip2 bi S.au S.uw).symm
  have sc : side a = side c := G.bip2 bi S.ab S.bc
  have ha : x ≠ a := fun e => bi hx (by simpa [e] using sa)
  have hcx : x ≠ c := fun e => bi hx (by simpa [e] using sa.trans sc)

  have p1 := seven_arc_one G S
  have p2 := seven_arc_two G S
  have f1 : x ∉ [w,u,a,b,c,d] := by simp [hw,hu,ha,hb,hcx,hd]
  have f2 : x ∉ [w,u,a,d,c,b] := by simp [hw,hu,ha,hb,hcx,hd]
  have q1 := G.color_in_path_of_adj_fresh H p1 rfl (G.flip hx) f1
  have q2 := G.color_in_path_of_adj_fresh H p2 rfl (G.flip hx) f2
  simp only [pathColors,G.color_symm x w,G.color_symm w u,G.color_symm u a,G.color_symm a d,
    G.color_symm d c,G.color_symm c b,List.mem_cons,List.not_mem_nil,or_false] at q1 q2 ⊢
  rcases q1 with h|h|h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · rcases q2 with k|k|k|k|k
    · exact Or.inr (Or.inl k)
    · exact Or.inl k
    · exact False.elim ((List.nodup_cons.mp S.cols).1 (by simp [h.symm.trans k]))
    · exact Or.inr (Or.inr (Or.inr k))
    · exact Or.inr (Or.inr (Or.inl k))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem seven_tail_degree_le_four {side : V → Bool} (bi : G.Bipartite side)
    (P : G.Proper) (H : ¬ G.HasSix) (ht : ¬ G.HasTheta) {a b c d u w z : V}
    (S : G.SevenSupport a b c d u w z) : G.deg w ≤ 4 := by
  have hn : ((G.neighbors w).map (G.color w)).Nodup := by
    change ((G.neighbors w).map (G.color w)).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    exact (G.nodup_neighbors w).imp_of_mem
      (fun {_x _y} hx hy ne => fun eq =>
        ne (P (G.mem_neighbors.mp hx) (G.mem_neighbors.mp hy) eq))
  have h := length_le_of_nodup_contained hn
    (r := [G.color a u,G.color u w,G.color b c,G.color c d]) (by
      intro c hc
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
      exact G.seven_tail_color bi P H ht S (G.mem_neighbors.mp hx))
  simpa [deg] using h


theorem no_theta_in_four_core {side : V → Bool} (bi : G.Bipartite side)
    (k23 : G.K23Free) (proper : G.Proper) (noSix : ¬ G.HasSix)
    (hd : ∀ v ∈ G.vertices, 4 ≤ G.deg v) : ¬ G.HasTheta := by
  classical
  rintro ⟨a,b,c,d,u,w,nd,hw,hc⟩
  obtain ⟨ab,bc,cd,da,au,uw,wb,_⟩ := hw
  have n' : [a,b,d,c,u,w].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd ⊢
    simp_all [ne_comm]
  have c' : [G.color a b,G.color a d,G.color d c,G.color c b,
      G.color a u,G.color u w,G.color w b].Nodup := by
    simp only [pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      G.color_symm a d,G.color_symm d c,G.color_symm c b] at hc ⊢
    simp_all [ne_comm]
  exact noSix (G.hasSix_of_rainbow_theta proper bi k23 a b d c u w n'
    ab (G.flip da) (G.flip cd) (G.flip bc) au uw wb c'
    (hd d (G.ends da).1) (hd u (G.ends au).2))

theorem seven_support_of_named_trace {a b c d u w z : V}
    (nd : [w,u,a,b,c,d,z].Nodup) (hw : G.walk [w,u,a,b,c,d,a,z])
    (colors : (G.pathColors [w,u,a,b,c,d,a,z]).Nodup) :
    G.SevenSupport a b c d u w z := by
  obtain ⟨wu,ua,ab,bc,cd,da,az,_⟩ := hw
  refine ⟨?_,ab,bc,cd,da,G.flip ua,G.flip wu,az,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd ⊢
    simp_all [ne_comm]
  · simp only [pathColors, G.color_symm u a,G.color_symm w u,
        List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at colors ⊢
    simp_all [ne_comm]

theorem seven_tail_four_core_degree {side : V → Bool} (bi : G.Bipartite side)
    (k23 : G.K23Free) (proper : G.Proper) (noSix : ¬ G.HasSix)
    (hd : ∀ v ∈ G.vertices, 4 ≤ G.deg v)
    {a b c d u w z : V} (S : G.SevenSupport a b c d u w z) :
    G.deg w = 4 := by
  have up := G.seven_tail_degree_le_four bi proper noSix
    (G.no_theta_in_four_core bi k23 proper noSix hd) S
  have low := hd w (G.ends S.uw).2
  omega


theorem seven_tail_four_core_palette {side : V → Bool} (bi : G.Bipartite side)
    (k23 : G.K23Free) (proper : G.Proper) (noSix : ¬ G.HasSix)
    (hd : ∀ v ∈ G.vertices, 4 ≤ G.deg v)
    {a b c d u w z : V} (S : G.SevenSupport a b c d u w z) (k : Nat) :
    k ∈ (G.neighbors w).map (G.color w) ↔
      k ∈ [G.color a u,G.color u w,G.color b c,G.color c d] := by
  let L := (G.neighbors w).map (G.color w)
  let R := [G.color a u,G.color u w,G.color b c,G.color c d]
  have noTheta := G.no_theta_in_four_core bi k23 proper noSix hd
  have sub : ∀ c ∈ L, c ∈ R := by
    intro c hc
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
    exact G.seven_tail_color bi proper noSix noTheta S (G.mem_neighbors.mp hx)
  change k ∈ L ↔ k ∈ R
  refine ⟨sub k, fun hk => ?_⟩
  apply Classical.byContradiction
  intro absent
  have hn : L.Nodup := by
    change ((G.neighbors w).map (G.color w)).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    exact (G.nodup_neighbors w).imp_of_mem
      (fun {_ _} hx hy ne eq => ne (proper (G.mem_neighbors.mp hx) (G.mem_neighbors.mp hy) eq))
  have small := length_le_of_nodup_contained hn (r := R.erase k) (by
    intro c hc
    have ne : c ≠ k := fun e => absent (e ▸ hc)
    exact (List.mem_erase_of_ne ne).mpr (sub c hc))
  have hl : L.length = 4 := by simpa [L,deg] using G.seven_tail_four_core_degree bi k23 proper noSix hd S
  have erased := List.length_erase_of_mem hk
  have hr : R.length = 4 := rfl
  omega

end Graph
end RainbowSix
