import RainbowSix.Check
import RainbowSix.Graph

namespace RainbowSix
namespace Graph

variable {V : Type} (G : Graph V)

theorem walk_colors_snoc (x : V) (l : List V) (v : V)
    (h : G.walk (x::l)) (e : G.adj ((x::l).getLastD x) v = true) :
    G.walk ((x::l) ++ [v]) ∧
    G.pathColors ((x::l) ++ [v]) = G.pathColors (x::l) ++ [G.color ((x::l).getLastD x) v] := by
  induction l generalizing x with
  | nil => exact ⟨⟨e, trivial⟩, rfl⟩
  | cons y l ih =>
    have e' : G.adj ((y::l).getLastD y) v = true := by
      simpa only [List.getLastD_cons] using e
    have hh := ih y h.2 e'
    exact ⟨⟨h.1, hh.1⟩, by
      change G.color x y :: G.pathColors ((y::l) ++ [v]) =
        G.color x y :: (G.pathColors (y::l) ++ [G.color ((x::y::l).getLastD x) v])
      rw [hh.2]
      simp only [List.getLastD_cons]⟩

theorem walk_colors_reverse (p : List V) (h : G.walk p) :
    G.walk p.reverse ∧ G.pathColors p.reverse = (G.pathColors p).reverse := by
  induction p with
  | nil => exact ⟨trivial,rfl⟩
  | cons x l ih =>
    cases l with
    | nil => exact ⟨trivial,rfl⟩
    | cons y l =>
      obtain ⟨hw,hc⟩ := ih h.2
      have n : (y::l).reverse ≠ [] := by simp
      obtain ⟨z,t,hzt⟩ := List.exists_cons_of_ne_nil n
      have last : (z::t).getLastD z = y := by
        have hlast : (z::t).getLast? = some y := by
          rw [← hzt, List.getLast?_eq_head?_reverse, List.reverse_reverse]
          rfl
        change ((z::t).getLast?).getD z = y
        rw [hlast]
        rfl
      rw [List.reverse_cons, hzt]
      have he : G.adj ((z::t).getLastD z) x = true := last ▸ G.flip h.1
      have h' := G.walk_colors_snoc z t x (hzt ▸ hw) he
      refine ⟨h'.1,?_⟩
      rw [h'.2,last,G.color_symm y x,← hzt,hc]
      simp only [pathColors, List.reverse_cons]

end Graph
namespace Check

variable {V : Type}

def RealEdge (G : Graph V) (vertex : Nat → V) (color : Nat → Nat) (e : Edge) : Prop :=
  G.adj (vertex e.u) (vertex e.v) = true ∧
  G.color (vertex e.u) (vertex e.v) = color e.c

theorem incident_real (G : Graph V) (vertex : Nat → V) (color : Nat → Nat)
    {g : Edges} (real : ∀ e ∈ g, RealEdge G vertex color e)
    {u v c : Nat} (h : (v,c) ∈ incident g u) :
    RealEdge G vertex color ⟨u,v,c⟩ := by
  obtain ⟨e,he,hfrom⟩ := List.mem_filterMap.mp h
  have hh := real e he
  unfold Edge.from at hfrom
  split at hfrom
  · rename_i h
    simp only [beq_iff_eq, Option.some.injEq, Prod.mk.injEq] at h hfrom
    obtain ⟨rfl,rfl⟩ := hfrom
    subst u
    exact hh
  · split at hfrom
    · rename_i h
      simp only [beq_iff_eq, Option.some.injEq, Prod.mk.injEq] at h hfrom
      obtain ⟨rfl,rfl⟩ := hfrom
      subst u
      exact ⟨G.flip hh.1,(G.color_symm _ _).trans hh.2⟩
    · contradiction

theorem incident_bounds {g : Edges} {b k u v c : Nat}
    (bounds : ∀ e ∈ g, e.u < b ∧ e.v < b ∧ e.c < k)
    (h : (v,c) ∈ incident g u) : u < b ∧ v < b ∧ c < k := by
  obtain ⟨e,he,hfrom⟩ := List.mem_filterMap.mp h
  obtain ⟨hu,hv,hc⟩ := bounds e he
  unfold Edge.from at hfrom
  split at hfrom
  · rename_i h
    simp only [beq_iff_eq, Option.some.injEq, Prod.mk.injEq] at h hfrom
    obtain ⟨rfl,rfl⟩ := hfrom
    subst u
    exact ⟨hu,hv,hc⟩
  · split at hfrom
    · rename_i h
      simp only [beq_iff_eq, Option.some.injEq, Prod.mk.injEq] at h hfrom
      obtain ⟨rfl,rfl⟩ := hfrom
      subst u
      exact ⟨hv,hu,hc⟩
    · contradiction

structure Acc (G : Graph V) (vertex : Nat → V) (color : Nat → Nat)
    (b k : Nat) (vs cs : List Nat) : Prop where
  boundedV : ∀ v ∈ vs, v < b
  boundedC : ∀ c ∈ cs, c < k
  nodupV : (vs.map vertex).Nodup
  nodupC : (cs.map color).Nodup
  walk : G.walk (vs.map vertex)
  colors : G.pathColors (vs.map vertex) = cs.map color

theorem acc_prepend (G : Graph V) (vertex : Nat → V) (color : Nat → Nat)
    {b k u v c : Nat} {vs cs : List Nat}
    (vi : ∀ {i j}, i < b → j < b → vertex i = vertex j → i=j)
    (ci : ∀ {i j}, i < k → j < k → color i = color j → i=j)
    (prev : Acc G vertex color b k (u::vs) cs)
    (adj : RealEdge G vertex color ⟨u,v,c⟩) (vb : v < b) (cb : c < k)
    (vf : v ∉ u::vs) (cf : c ∉ cs) :
    Acc G vertex color b k (v::u::vs) (c::cs) := by
  constructor
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact vb
    · exact prev.boundedV _ hj
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact cb
    · exact prev.boundedC _ hj
  · refine List.nodup_cons.mpr ⟨?_,prev.nodupV⟩
    intro hm
    obtain ⟨z,hz,h⟩ := List.mem_map.mp hm
    exact vf ((vi vb (prev.boundedV _ hz) h.symm).symm ▸ hz)
  · refine List.nodup_cons.mpr ⟨?_,prev.nodupC⟩
    intro hm
    obtain ⟨z,hz,h⟩ := List.mem_map.mp hm
    exact cf ((ci cb (prev.boundedC _ hz) h.symm).symm ▸ hz)
  · exact ⟨G.flip adj.1,prev.walk⟩
  · change G.color (vertex v) (vertex u) :: G.pathColors ((u::vs).map vertex) = _
    rw [G.color_symm (vertex v) (vertex u),adj.2,prev.colors]
    rfl

theorem acc_reverse (G : Graph V) (vertex : Nat → V) (color : Nat → Nat)
    {b k : Nat} {vs cs : List Nat} (ac : Acc G vertex color b k vs cs) :
    Acc G vertex color b k vs.reverse cs.reverse := by
  have hw := G.walk_colors_reverse _ ac.walk
  refine ⟨fun v hv => ac.boundedV v (by simpa using hv),
    fun c hc => ac.boundedC c (by simpa using hc),?_,?_,?_,?_⟩
  · simpa [List.map_reverse,List.Nodup,List.pairwise_reverse,ne_comm] using ac.nodupV
  · simpa [List.map_reverse,List.Nodup,List.pairwise_reverse,ne_comm] using ac.nodupC
  · simpa [List.map_reverse] using hw.1
  · simpa [List.map_reverse,ac.colors] using hw.2

theorem stretch_acc (G : Graph V) (vertex : Nat → V) (color : Nat → Nat)
    {g : Edges} {b k : Nat}
    (real : ∀ e ∈ g, RealEdge G vertex color e)
    (bounds : ∀ e ∈ g, e.u < b ∧ e.v < b ∧ e.c < k)
    (vi : ∀ {i j}, i < b → j < b → vertex i = vertex j → i=j)
    (ci : ∀ {i j}, i < k → j < k → color i = color j → i=j)
    {done : Nat → List Nat → List Nat → Prop} {d u : Nat} {ls cs : List Nat}
    (s : Stretch g done d u ls cs) :
    ∀ vs, ls = u::vs → Acc G vertex color b k ls cs →
      ∃ (q : List Nat) (v : Nat) (ws ds : List Nat),
      v::ws = q ++ ls ∧ q.length = d ∧ Acc G vertex color b k (v::ws) ds ∧ done v (v::ws) ds := by
  induction s with
  | stop hd =>
    intro vs hls ac
    subst hls
    exact ⟨[],_,vs,_,rfl,rfl,ac,hd⟩
  | @step d u ls cs v c h hv hc hnext ih =>
    intro vs hls ac
    subst hls
    have bb := incident_bounds bounds h
    have ac' := acc_prepend G vertex color vi ci ac (incident_real G vertex color real h) bb.2.1 bb.2.2 hv hc
    obtain ⟨q,z,ws,ds,hp,hq,hw,hd⟩ := ih (u::vs) rfl ac'
    refine ⟨q ++ [v],z,ws,ds,?_,by simp [hq],hw,hd⟩
    simpa [List.append_assoc] using hp

theorem stretch_sets {g : Edges} {d u : Nat} {vs cs ys ds : List Nat}
    {done : Nat → List Nat → List Nat → Prop}
    (s : Stretch g done d u vs cs)
    (sameV : ∀ x, x ∈ vs ↔ x ∈ ys) (sameC : ∀ c, c ∈ cs ↔ c ∈ ds) :
    Stretch g (fun _ _ _ => True) d u ys ds := by
  induction s generalizing ys ds with
  | stop _ => exact .stop trivial
  | step h hv hc _ ih =>
    apply Stretch.step h (fun hy => hv ((sameV _).mpr hy)) (fun hd => hc ((sameC _).mpr hd))
    exact ih (fun x => by simp [sameV x]) (fun c => by simp [sameC c])

theorem through_sound (G : Graph V) (vertex : Nat → V) (color : Nat → Nat)
    (g : Edges) (e : Edge) (b k : Nat)
    (real : ∀ f ∈ g, RealEdge G vertex color f)
    (bounds : ∀ f ∈ g, f.u < b ∧ f.v < b ∧ f.c < k)
    (vi : ∀ {i j}, i < b → j < b → vertex i = vertex j → i=j)
    (ci : ∀ {i j}, i < k → j < k → color i = color j → i=j)
    (er : RealEdge G vertex color e) (eb : e.u < b ∧ e.v < b ∧ e.c < k)
    (ht : through g e = true) : G.HasSix := by
  unfold through at ht
  obtain ⟨d,hd,h⟩ := List.any_eq_true.mp ht
  have dlt := List.mem_range.mp hd
  have ac : Acc G vertex color b k [e.u,e.v] [e.c] := by
    refine ⟨?_,?_,?_,by simp,⟨er.1,trivial⟩,?_⟩
    · intro v hv
      simp at hv
      rcases hv with rfl | rfl
      · exact eb.1
      · exact eb.2.1
    · intro c hc
      simpa using (show c = e.c → c < k from fun h => h.symm ▸ eb.2.2) (by simpa using hc)
    · simpa using G.ne_of_adj er.1
    · exact congrArg (fun c => [c]) er.2
  obtain ⟨q,z,ws,ds,hq,hlen,ha,hinner⟩ := stretch_acc G vertex color real bounds vi ci
    ((stretch_true_iff _ _ _ _ _ _).mp h) [e.v] rfl ac
  have rh : (z::ws).reverse = e.v :: e.u :: q.reverse := by
    rw [hq, List.reverse_append]
    rfl
  have hacc := acc_reverse G vertex color ha
  rw [rh] at hacc
  have hdrev := (stretch_true_iff _ _ _ _ _ _).mp hinner
  -- The second stretch uses the original color set, in arbitrary order.
  have h2 := stretch_sets (ys := e.v :: e.u :: q.reverse) (ds := ds.reverse) hdrev
    (fun x => by rw [← rh]; simp [or_comm]) (fun c => by simp)
  obtain ⟨q',v,q'',cs',heq,len',haf,_⟩ := stretch_acc G vertex color real bounds vi ci h2 _ rfl hacc
  refine ⟨(v::q'').map vertex,?_,haf.nodupV,haf.walk,?_⟩
  · rw [List.length_map,heq,List.length_append,len']
    simp only [List.length_cons,List.length_reverse,hlen]
    omega
  · rw [haf.colors]
    exact haf.nodupC

end Check
end RainbowSix
