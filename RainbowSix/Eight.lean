import RainbowSix.Bridge

namespace RainbowSix
namespace Graph

variable {V : Type} (G : Graph V)

/-- Named support of a square with two disjoint two-edge tails based at one corner. -/
structure EightSupport (G : Graph V) (a b c d u w p z : V) : Prop where
  verts : [a,b,c,d,u,w,p,z].Nodup
  ab : G.adj a b = true
  bc : G.adj b c = true
  cd : G.adj c d = true
  da : G.adj d a = true
  au : G.adj a u = true
  uw : G.adj u w = true
  ap : G.adj a p = true
  pz : G.adj p z = true
  cols : [G.color a b,G.color b c,G.color c d,G.color d a,
          G.color a u,G.color u w,G.color a p,G.color p z].Nodup

theorem color_in_path_of_adj_fresh {x y : V} {l : List V}
    (no : ¬ G.HasSix) (h : G.RainbowPath (y :: l))
    (len : l.length = 5) (ha : G.adj x y = true)
    (fresh : x ∉ y :: l) : G.color x y ∈ G.pathColors (y :: l) := by
  apply Classical.byContradiction
  intro hc
  apply no
  refine ⟨x :: y :: l, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
  · exact List.nodup_cons.mpr ⟨fresh,h.1⟩
  · exact ⟨ha,h.2.1⟩
  · exact List.nodup_cons.mpr ⟨hc,h.2.2⟩

/-- An opposite-corner edge of an opposite-tail color already gives a
six-edge path, using the other direction around the square as needed. -/
theorem eight_otherTail_hasSix {a b c d u w p z h : V}
    (E : G.EightSupport a b c d u w p z)
    (hw : G.adj w h = true) (hc : G.adj h c = true)
    (hn : h ∉ [a,b,c,d,u,w])
    (hm : G.color w h = G.color b c ∨ G.color w h = G.color c d)
    (ho : G.color h c = G.color a p ∨ G.color h c = G.color p z) :
    G.HasSix := by
  have hn' := E.verts
  have hcol := E.cols
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn' hcol hn
  rcases hm with hm | hm
  · refine ⟨[u,w,h,c,d,a,b], rfl, ?_, ?_, ?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
      simp_all [ne_comm]
    · exact ⟨E.uw,hw,hc,E.cd,E.da,E.ab,trivial⟩
    · simp only [Graph.pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,hm]
      rcases ho with ho | ho <;> simp_all [ne_comm]
  · refine ⟨[u,w,h,c,b,a,d], rfl, ?_, ?_, ?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
      simp_all [ne_comm]
    · exact ⟨E.uw,hw,hc,G.flip E.bc,G.flip E.ab,G.flip E.da,trivial⟩
    · simp only [Graph.pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,hm,
        G.color_symm c b,G.color_symm b a,G.color_symm a d]
      rcases ho with ho | ho <;> simp_all [ne_comm]

private theorem EightSupport.swapTails {a b c d u w p z : V}
    (E : G.EightSupport a b c d u w p z) : G.EightSupport a b c d p z u w := by
  refine ⟨?_, E.ab,E.bc,E.cd,E.da,E.ap,E.pz,E.au,E.uw,?_⟩
  · have hs := E.verts
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs ⊢
    simp_all [ne_comm]
  · have hs := E.cols
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs ⊢
    simp_all [ne_comm]

private theorem EightSupport.reflect {a b c d u w p z : V}
    (E : G.EightSupport a b c d u w p z) : G.EightSupport a d c b u w p z := by
  refine ⟨?_, G.flip E.da,G.flip E.cd,G.flip E.bc,G.flip E.ab,E.au,E.uw,E.ap,E.pz,?_⟩
  · have hs := E.verts
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs ⊢
    simp_all [ne_comm]
  · have hs := E.cols
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      G.color_symm a d,G.color_symm d c,G.color_symm c b,G.color_symm b a] at hs ⊢
    simp_all [ne_comm]

private theorem tail_path_forward {a b c d u w p z : V} (E : G.EightSupport a b c d u w p z) :
    G.RainbowPath [w,u,a,b,c,d] := by
  refine ⟨?_, ⟨G.flip E.uw,G.flip E.au,E.ab,E.bc,E.cd,trivial⟩, ?_⟩
  · have hs := E.verts
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs ⊢
    simp_all [ne_comm]
  · have hs := E.cols
    simp only [Graph.pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      G.color_symm w u,G.color_symm u a] at hs ⊢
    simp_all [ne_comm]

theorem eight_tail_palette {a b c d u w p z h : V}
    (E : G.EightSupport a b c d u w p z) (hp : G.Proper) (no : ¬ G.HasSix)
    (hw : G.adj w h = true) (hn : h ∉ [a,b,c,d,u,w]) :
    G.color w h = G.color a u ∨ G.color w h = G.color b c ∨ G.color w h = G.color c d := by
  have hn' := hn
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hn'
  have one := G.color_in_path_of_adj_fresh no (G.tail_path_forward E) rfl (G.flip hw)
    (by simpa only [List.mem_cons,List.not_mem_nil,or_false,not_or] using
      (show h ≠ w ∧ h ≠ u ∧ h ≠ a ∧ h ≠ b ∧ h ≠ c ∧ h ≠ d from
       ⟨hn'.2.2.2.2.2,hn'.2.2.2.2.1,hn'.1,hn'.2.1,hn'.2.2.1,hn'.2.2.2.1⟩))
  have two := G.color_in_path_of_adj_fresh no
    (G.tail_path_forward (E.reflect G)) rfl (G.flip hw)
    (by simpa only [List.mem_cons,List.not_mem_nil,or_false,not_or] using
      (show h ≠ w ∧ h ≠ u ∧ h ≠ a ∧ h ≠ d ∧ h ≠ c ∧ h ≠ b from
       ⟨hn'.2.2.2.2.2,hn'.2.2.2.2.1,hn'.1,hn'.2.2.2.1,hn'.2.2.1,hn'.2.1⟩))
  have hwU : G.color w h ≠ G.color u w := by
    rw [G.color_symm u w]
    exact G.color_ne hp hw (G.flip E.uw) hn'.2.2.2.2.1
  have hs := E.cols
  simp only [Graph.pathColors,List.mem_cons,List.not_mem_nil,or_false,G.color_symm h w,
    G.color_symm w u,G.color_symm u a,G.color_symm a d,G.color_symm d c,G.color_symm c b] at one two
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  rcases one with one | one | one | one | one
  · exact (hwU one).elim
  · exact Or.inl one
  · rcases two with two | two | two | two | two <;> simp_all [ne_comm]
  · exact Or.inr (Or.inl one)
  · exact Or.inr (Or.inr one)

private theorem side_ne_vertex {side : V → Bool} {v x : V}
    (h : side v ≠ side x) : v ≠ x := fun e => h (congrArg side e)

theorem eight_tail_type {a b c d u w p z : V} {side : V → Bool}
    (E : G.EightSupport a b c d u w p z) (hp : G.Proper) (hb : G.Bipartite side)
    (hk : G.K23Free) (no : ¬ G.HasSix) (deg : 4 ≤ G.deg w) :
    ∃ h, G.adj w h = true ∧ h ∉ [a,b,c,d,u,w] ∧
      (G.color w h = G.color b c ∨ G.color w h = G.color c d) := by
  classical
  apply Classical.byContradiction
  intro noType
  have hv := E.verts
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hv
  have contact : ∃ k, (G.adj w b = true → b = k) ∧ (G.adj w d = true → d = k) := by
    by_cases bd : G.adj w b = true
    · refine ⟨b,fun _ => rfl,?_⟩
      intro wd
      exact False.elim (hk hv.1.2.2.2.2.1 hv.2.1.2.1 hv.2.1.2.2.1 hv.2.2.2.1.1
        E.ab (G.flip E.da) E.au bd wd (G.flip E.uw))
    · exact ⟨d,fun h => (bd h).elim,fun _ => rfl⟩
  obtain ⟨k,hkb,hkd⟩ := contact
  have aux : ∃ t, ∀ x, G.adj w x = true → G.color w x = G.color a u → x = t := by
    by_cases h : ∃ x, G.adj w x = true ∧ G.color w x = G.color a u
    · obtain ⟨t,ta,tc⟩ := h
      exact ⟨t,fun x xa xc => hp xa ta (xc.trans tc.symm)⟩
    · exact ⟨u,fun x xa xc => (h ⟨x,xa,xc⟩).elim⟩
  obtain ⟨t,ht⟩ := aux
  have saw := G.bip2 hb E.au E.uw
  have sac := G.bip2 hb E.ab E.bc
  have len := length_le_of_nodup_contained (G.nodup_neighbors w) (r := [u,k,t]) (by
    intro x hx
    have ha := G.mem_neighbors.mp hx
    by_cases xu : x = u
    · simp [xu]
    by_cases xb : x = b
    · subst x
      simp [hkb ha]
    by_cases xd : x = d
    · subst x
      simp [hkd ha]
    have xw : x ≠ w := Ne.symm (G.ne_of_adj ha)
    have xa : x ≠ a := side_ne_vertex (fun eq => hb ha (saw.symm.trans eq.symm))
    have xc : x ≠ c := side_ne_vertex (fun eq => hb ha (saw.symm.trans (sac.trans eq.symm)))
    have fresh : x ∉ [a,b,c,d,u,w] := by
      simp [xa,xb,xc,xd,xu,xw]
    have color := G.eight_tail_palette E hp no ha fresh
    rcases color with prior | middle
    · simp [ht x ha prior]
    · exact (noType ⟨x,ha,fresh,middle⟩).elim)
  simp only [List.length_cons,List.length_nil] at len
  change 4 ≤ (G.neighbors w).length at deg
  omega

private theorem corner_no_midpoint {a b c d u w p z : V}
    (E : G.EightSupport a b c d u w p z) (hk : G.K23Free) :
    G.adj c u ≠ true := by
  intro hu
  have v := E.verts
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at v
  exact hk v.1.2.1 v.2.1.2.1 v.2.1.2.2.1 v.2.2.2.1.1
    E.ab (G.flip E.da) E.au (G.flip E.bc) E.cd hu

private theorem corner_path_of_type_two {a b c d u w p z h : V}
    (E : G.EightSupport a b c d u w p z) (hw : G.adj w h = true)
    (fresh : h ∉ [a,b,c,d,u,w]) (M : G.color w h = G.color b c) :
    G.RainbowPath [c,d,a,u,w,h] := by
  refine ⟨?_,⟨E.cd,E.da,E.au,E.uw,hw,trivial⟩,?_⟩
  · have hs := E.verts
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs fresh ⊢
    simp_all [ne_comm]
  · have cs := E.cols
    simp only [Graph.pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,M] at cs ⊢
    simp_all [ne_comm]

theorem eight_corner_palette_two {a b c d u w p z h t : V} {side : V → Bool}
    (E : G.EightSupport a b c d u w p z) (hp : G.Proper) (hb : G.Bipartite side)
    (hk : G.K23Free) (no : ¬ G.HasSix) (hw : G.adj w h = true)
    (fresh : h ∉ [a,b,c,d,u,w]) (M : G.color w h = G.color b c)
    (ct : G.adj c t = true) (nb : t ≠ b) (nd : t ≠ d) (nh : t ≠ h) :
    G.color c t = G.color a u ∨ G.color c t = G.color u w ∨ G.color c t = G.color d a := by
  have nc := Ne.symm (G.ne_of_adj ct)
  have saw := G.bip2 hb E.au E.uw
  have sac := G.bip2 hb E.ab E.bc
  have na : t ≠ a := side_ne_vertex (fun eq => hb ct (sac.symm.trans eq.symm))
  have nw : t ≠ w := side_ne_vertex (fun eq => hb ct (sac.symm.trans (saw.trans eq.symm)))
  have nu : t ≠ u := fun eq => G.corner_no_midpoint E hk (eq ▸ ct)
  have p := G.color_in_path_of_adj_fresh no
    (G.corner_path_of_type_two E hw fresh M) rfl (G.flip ct) (by simp [nc,nd,na,nu,nw,nh])
  have ncd := G.color_ne hp ct E.cd nd
  have nbc := G.color_ne hp ct (G.flip E.bc) nb
  rw [G.color_symm c b] at nbc
  simp only [Graph.pathColors,List.mem_cons,List.not_mem_nil,or_false,G.color_symm t c,M] at p
  rcases p with p | p | p | p | p
  · exact (ncd p).elim
  · exact Or.inr (Or.inr p)
  · exact Or.inl p
  · exact Or.inr (Or.inl p)
  · exact (nbc p).elim

theorem eight_corner_palette_three {a b c d u w p z h t : V} {side : V → Bool}
    (E : G.EightSupport a b c d u w p z) (hp : G.Proper) (hb : G.Bipartite side)
    (hk : G.K23Free) (no : ¬ G.HasSix) (hw : G.adj w h = true)
    (fresh : h ∉ [a,b,c,d,u,w]) (M : G.color w h = G.color c d)
    (ct : G.adj c t = true) (nb : t ≠ b) (nd : t ≠ d) (nh : t ≠ h) :
    G.color c t = G.color a u ∨ G.color c t = G.color u w ∨ G.color c t = G.color a b := by
  simpa only [G.color_symm b a] using G.eight_corner_palette_two (E.reflect G) hp hb hk no hw
    (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at fresh ⊢; simp_all)
    (by rwa [G.color_symm d c]) ct nd nb nh

private theorem eight_tips_neighbors_ne {a b c d u w p z h j : V}
    (E : G.EightSupport a b c d u w p z) (hp : G.Proper) (no : ¬ G.HasSix)
    (hw : G.adj w h = true) (hz : G.adj z j = true)
    (fw : h ∉ [a,b,c,d,u,w]) (fz : j ∉ [a,b,c,d,p,z])
    (Mw : G.color w h = G.color b c ∨ G.color w h = G.color c d)
    (Mz : G.color z j = G.color b c ∨ G.color z j = G.color c d) : h ≠ j := by
  intro eq
  subst j
  have v := E.verts
  have k := E.cols
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at v k
  have wz : w ≠ z := v.2.2.2.2.2.1.2
  have neq := G.color_ne hp (G.flip hw) (G.flip hz) wz
  rw [G.color_symm h w,G.color_symm h z] at neq
  have check : [b,a,u,w,h,z,p].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at fw fz ⊢
    simp_all [ne_comm]
  have edges : G.walk [b,a,u,w,h,z,p] :=
    ⟨G.flip E.ab,E.au,E.uw,hw,G.flip hz,G.flip E.pz,trivial⟩
  rcases Mw with Mw | Mw <;> rcases Mz with Mz | Mz
  · exact neq (Mw.trans Mz.symm)
  · apply no
    refine ⟨[b,a,u,w,h,z,p],rfl,check,edges,?_⟩
    simp only [Graph.pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      G.color_symm b a,G.color_symm h z,G.color_symm z p,Mw,Mz]
    simp_all [ne_comm]
  · apply no
    refine ⟨[b,a,u,w,h,z,p],rfl,check,edges,?_⟩
    simp only [Graph.pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      G.color_symm b a,G.color_symm h z,G.color_symm z p,Mw,Mz]
    simp_all [ne_comm]
  · exact neq (Mw.trans Mz.symm)

private theorem exists_neighbor_outside {x : V} (L : List V) (hl : L.length < G.deg x) :
    ∃ t, G.adj x t = true ∧ t ∉ L := by
  classical
  apply Classical.byContradiction
  intro h
  have bad := length_le_of_nodup_contained (G.nodup_neighbors x) (r := L)
    (by intro t ht; exact Classical.byContradiction (fun hnt => h ⟨t,G.mem_neighbors.mp ht,hnt⟩))
  exact Nat.not_lt_of_ge bad hl

private theorem eight_cross_exception {a b c d u w p z h j : V} {side : V → Bool}
    (E : G.EightSupport a b c d u w p z) (hb : G.Bipartite side)
    (hk : G.K23Free) (no : ¬ G.HasSix)
    (hw : G.adj w h = true) (hz : G.adj z j = true)
    (hc : G.adj c h = true) (jc : G.adj c j = true)
    (fw : h ∉ [a,b,c,d,u,w]) (fz : j ∉ [a,b,c,d,p,z])
    (hj : h ≠ j)
    {rW rZ : Nat}
    (Mw : (G.color w h = G.color b c ∧ rW = G.color d a) ∨
          (G.color w h = G.color c d ∧ rW = G.color a b))
    (Mz : (G.color z j = G.color b c ∧ rZ = G.color d a) ∨
          (G.color z j = G.color c d ∧ rZ = G.color a b))
    (neq : rW ≠ rZ) (hchi : G.color c h = rZ) (jchi : G.color c j = rW) : False := by
  have v := E.verts
  have k := E.cols
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at v k
  have hu : j ≠ u := fun eq => G.corner_no_midpoint E hk (eq ▸ jc)
  have hP : h ≠ p := fun eq => G.corner_no_midpoint (E.swapTails G) hk (eq ▸ hc)
  have swz := (G.bip2 hb E.au E.uw).symm.trans (G.bip2 hb E.ap E.pz)
  have hZ : h ≠ z := side_ne_vertex (fun eq => hb hw (swz.trans eq.symm))
  have jW : j ≠ w := side_ne_vertex (fun eq => hb hz (swz.symm.trans eq.symm))
  have check : [u,w,h,c,j,z,p].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at fw fz ⊢
    simp_all [ne_comm]
  have edges : G.walk [u,w,h,c,j,z,p] :=
    ⟨E.uw,hw,G.flip hc,jc,G.flip hz,G.flip E.pz,trivial⟩
  rcases Mw with ⟨Mw,ew⟩ | ⟨Mw,ew⟩ <;> rcases Mz with ⟨Mz,ez⟩ | ⟨Mz,ez⟩
  · exact neq (ew.trans ez.symm)
  · apply no
    refine ⟨[u,w,h,c,j,z,p],rfl,check,edges,?_⟩
    simp only [Graph.pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      G.color_symm h c,G.color_symm j z,G.color_symm z p,Mw,Mz,hchi,jchi,ew,ez]
    simp_all [ne_comm]
  · apply no
    refine ⟨[u,w,h,c,j,z,p],rfl,check,edges,?_⟩
    simp only [Graph.pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      G.color_symm h c,G.color_symm j z,G.color_symm z p,Mw,Mz,hchi,jchi,ew,ez]
    simp_all [ne_comm]
  · exact neq (ew.trans ez.symm)

private theorem eight_pick_tail {a b c d u w p z : V} {side : V → Bool}
    (E : G.EightSupport a b c d u w p z) (hp : G.Proper) (hb : G.Bipartite side)
    (hk : G.K23Free) (no : ¬ G.HasSix) (deg : 4 ≤ G.deg w) :
    ∃ (h : V) (rW : Nat), G.adj w h = true ∧ h ∉ [a,b,c,d,u,w] ∧
      ((G.color w h = G.color b c ∧ rW = G.color d a) ∨
       (G.color w h = G.color c d ∧ rW = G.color a b)) := by
  obtain ⟨h,Ew,f,M⟩ := G.eight_tail_type E hp hb hk no deg
  rcases M with M | M
  · exact ⟨h,G.color d a,Ew,f,Or.inl ⟨M,rfl⟩⟩
  · exact ⟨h,G.color a b,Ew,f,Or.inr ⟨M,rfl⟩⟩

private theorem eight_choose_palette {a b c d u w p z h t : V} {side : V → Bool} {r : Nat}
    (E : G.EightSupport a b c d u w p z) (hp : G.Proper) (hb : G.Bipartite side)
    (hk : G.K23Free) (no : ¬ G.HasSix) (hw : G.adj w h = true)
    (fresh : h ∉ [a,b,c,d,u,w])
    (M : (G.color w h = G.color b c ∧ r = G.color d a) ∨
         (G.color w h = G.color c d ∧ r = G.color a b))
    (ct : G.adj c t = true) (nb : t ≠ b) (nd : t ≠ d) (nh : t ≠ h) :
    G.color c t = G.color a u ∨ G.color c t = G.color u w ∨ G.color c t = r := by
  rcases M with ⟨M,rfl⟩ | ⟨M,rfl⟩
  · exact G.eight_corner_palette_two E hp hb hk no hw fresh M ct nb nd nh
  · exact G.eight_corner_palette_three E hp hb hk no hw fresh M ct nb nd nh

set_option maxHeartbeats 1600000 in
private theorem eight_outer_case {a b c d u w p z h j t : V} {side : V → Bool}
    {rW rZ : Nat} (E : G.EightSupport a b c d u w p z)
    (hp : G.Proper) (hb : G.Bipartite side) (hk : G.K23Free) (no : ¬ G.HasSix)
    (hw : G.adj w h = true) (hz : G.adj z j = true)
    (fw : h ∉ [a,b,c,d,u,w]) (fz : j ∉ [a,b,c,d,p,z]) (hj : h ≠ j)
    (Mw : (G.color w h = G.color b c ∧ rW = G.color d a) ∨
          (G.color w h = G.color c d ∧ rW = G.color a b))
    (Mz : (G.color z j = G.color b c ∧ rZ = G.color d a) ∨
          (G.color z j = G.color c d ∧ rZ = G.color a b))
    (ct : G.adj c t = true) (nb : t ≠ b) (nd : t ≠ d) :
    (t = h ∧ G.color c t = rZ) ∨ (t = j ∧ G.color c t = rW) ∨
    (G.color c t = rW ∧ G.color c t = rZ) := by
  have E' := E.swapTails G
  have T {q ρ : Nat} : ((q = G.color b c ∧ ρ = G.color d a) ∨
                       (q = G.color c d ∧ ρ = G.color a b)) →
            q = G.color b c ∨ q = G.color c d := by
    rintro (⟨h,_⟩ | ⟨h,_⟩)
    · exact Or.inl h
    · exact Or.inr h
  by_cases th : t = h
  · subst t
    have q := G.eight_choose_palette E' hp hb hk no hz fz Mz ct nb nd hj
    refine Or.inl ⟨rfl,?_⟩
    rcases q with q | q | q
    · exact (no (G.eight_otherTail_hasSix E hw (G.flip ct) fw (T Mw)
               (Or.inl ((G.color_symm h c).trans q)))).elim
    · exact (no (G.eight_otherTail_hasSix E hw (G.flip ct) fw (T Mw)
               (Or.inr ((G.color_symm h c).trans q)))).elim
    · exact q
  by_cases tj : t = j
  · subst t
    have q := G.eight_choose_palette E hp hb hk no hw fw Mw ct nb nd (Ne.symm hj)
    refine Or.inr (Or.inl ⟨rfl,?_⟩)
    rcases q with q | q | q
    · exact (no (G.eight_otherTail_hasSix E' hz (G.flip ct) fz (T Mz)
               (Or.inl ((G.color_symm j c).trans q)))).elim
    · exact (no (G.eight_otherTail_hasSix E' hz (G.flip ct) fz (T Mz)
               (Or.inr ((G.color_symm j c).trans q)))).elim
    · exact q
  have P := G.eight_choose_palette E hp hb hk no hw fw Mw ct nb nd th
  have Q := G.eight_choose_palette E' hp hb hk no hz fz Mz ct nb nd tj
  refine Or.inr (Or.inr ?_)
  have k := E.cols
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at k
  rcases Mw with ⟨M,rfl⟩ | ⟨M,rfl⟩ <;> rcases Mz with ⟨N,rfl⟩ | ⟨N,rfl⟩ <;>
    rcases P with P | P | P <;> rcases Q with Q | Q | Q <;> simp_all [ne_comm]

/-- Local lemma A: no colorful eight-edge square-and-tails trail can have
all three of the opposite corner and both tail endpoints of degree four.
Only bipartiteness and absence of K₂,₃ are used. -/
theorem eight_support_hasSix {a b c d u w p z : V} {side : V → Bool}
    (E : G.EightSupport a b c d u w p z) (hp : G.Proper) (hb : G.Bipartite side)
    (hk : G.K23Free) (dw : 4 ≤ G.deg w) (dz : 4 ≤ G.deg z) (dc : 4 ≤ G.deg c) :
    G.HasSix := by
  apply Classical.byContradiction
  intro no
  obtain ⟨h,rW,hw,fw,Mw⟩ := G.eight_pick_tail E hp hb hk no dw
  obtain ⟨j,rZ,hz,fz,Mz⟩ := G.eight_pick_tail (E.swapTails G) hp hb hk no dz
  have T {q ρ : Nat} : ((q = G.color b c ∧ ρ = G.color d a) ∨
                       (q = G.color c d ∧ ρ = G.color a b)) →
            q = G.color b c ∨ q = G.color c d := by
    rintro (⟨h,_⟩ | ⟨h,_⟩)
    · exact Or.inl h
    · exact Or.inr h
  have hj := G.eight_tips_neighbors_ne E hp no hw hz fw fz (T Mw) (T Mz)
  obtain ⟨t,ct,ht⟩ := G.exists_neighbor_outside (x := c) [b,d] (by simp; omega)
  obtain ⟨s,cs,hs⟩ := G.exists_neighbor_outside (x := c) [b,d,t] (by simp; omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ht hs
  have ne := G.color_ne hp ct cs (Ne.symm hs.2.2)
  have Ct := G.eight_outer_case E hp hb hk no hw hz fw fz hj Mw Mz ct ht.1 ht.2
  have Cs := G.eight_outer_case E hp hb hk no hw hz fw fz hj Mw Mz cs hs.1 hs.2.1
  by_cases same : rW = rZ
  · have one : G.color c t = rW := by
      rcases Ct with h | h | h
      · exact h.2.trans same.symm
      · exact h.2
      · exact h.1
    have two : G.color c s = rW := by
      rcases Cs with h | h | h
      · exact h.2.trans same.symm
      · exact h.2
      · exact h.1
    exact ne (one.trans two.symm)
  rcases Ct with ⟨th,tr⟩ | ⟨tj,tr⟩ | ⟨tr₁,tr₂⟩
  · rcases Cs with ⟨sh,sr⟩ | ⟨sj,sr⟩ | ⟨sr₁,sr₂⟩
    · exact hs.2.2 (sh.trans th.symm)
    · subst t
      subst s
      exact G.eight_cross_exception E hb hk no hw hz ct cs fw fz hj Mw Mz same tr sr
    · exact same (sr₁.symm.trans sr₂)
  · rcases Cs with ⟨sh,sr⟩ | ⟨sj,sr⟩ | ⟨sr₁,sr₂⟩
    · subst t
      subst s
      exact G.eight_cross_exception E hb hk no hw hz cs ct fw fz hj Mw Mz same sr tr
    · exact hs.2.2 (sj.trans tj.symm)
    · exact same (sr₁.symm.trans sr₂)
  · exact same (tr₁.symm.trans tr₂)

/-- Convert the square-and-two-tails itinerary into named local support. -/
theorem eight_support_of_named_trace {a b c d u w p z : V}
    (distinct : [w,u,a,b,c,d,p,z].Nodup)
    (walk : G.walk [w,u,a,b,c,d,a,p,z])
    (rainbow : (G.pathColors [w,u,a,b,c,d,a,p,z]).Nodup) :
    G.EightSupport a b c d u w p z := by
  obtain ⟨wu,ua,ab,bc,cd,da,ap,pz,_⟩ := walk
  refine ⟨?_,ab,bc,cd,da,G.flip ua,G.flip wu,ap,pz,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at distinct ⊢
    simp_all [ne_comm]
  · simp only [Graph.pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      G.color_symm w u,G.color_symm u a] at rainbow ⊢
    simp_all [ne_comm]

end Graph
end RainbowSix
