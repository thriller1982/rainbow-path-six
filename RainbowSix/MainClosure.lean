import RainbowSix.Charge
import RainbowSix.FourCore
import RainbowSix.Opposite

namespace RainbowSix
namespace Graph

variable {V : Type}

/-- Name the seven-step square-with-tails route in its time orientation. -/
def namedSeven (startsLong : Bool) (w u a b c d z : V) : List V :=
  if startsLong then [w,u,a,b,c,d,a,z] else [z,a,d,c,b,a,u,w]

/-- Local geometry obligations C and D, stated for actual ordered graph walks,
not a hypothetical charge rule. The receiver has at most five edges; if it has
exactly five, the common edge is first or last. -/
def LocalOppositeCap (G : Graph V) : Prop :=
  ∀ (w u a b c d z : V) (startsLong : Bool)
    (A B C D : List V) (x y : V),
    [w,u,a,b,c,d,z].Nodup →
    G.OrderedWalk (namedSeven startsLong w u a b c d z) →
    namedSeven startsLong w u a b c d z = A ++ x :: y :: B →
    Swap.firstMarked startsLong ≤ A.length →
    A.length < Swap.firstMarked startsLong + 2 →
    G.OrderedWalk (C ++ y :: x :: D) →
    (C ++ y :: x :: D).length ≤ 6 ∧
      ((C ++ y :: x :: D).length = 6 → C.length = 0 ∨ C.length = 4)

variable [DecidableEq V]

/-- For the named seven-step routes, the repeated vertex is in slots 2 and 6
precisely when the long tail is traversed first. -/
def longTailFirst (S : List (Swap V)) (x : V) : Bool :=
  decide ((Swap.verticesOf S x)[2]? = (Swap.verticesOf S x)[6]?)

theorem longTailFirst_of_namedSeven {S : List (Swap V)} {x : V}
    {w u a b c d z : V} {long : Bool}
    (nd : [w,u,a,b,c,d,z].Nodup)
    (shape : Swap.verticesOf S x = namedSeven long w u a b c d z) :
    longTailFirst S x = long := by
  have ud : u ≠ d := fun h =>
    (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [h])
  cases long <;> simp [longTailFirst,shape,namedSeven,Ne.symm ud]

theorem ordered_schedule_walk (G : Graph V) (side : V → Bool)
    (bi : G.Bipartite side) (proper : G.Proper) (x : V) :
    G.OrderedWalk (Swap.verticesOf (G.schedule side) x) := by
  have valid (e : Swap V) (he : e ∈ G.schedule side) : e.Valid G := (G.mem_schedule.mp he).2
  obtain ⟨walk,colors⟩ := Swap.graph_walk_and_colors G (G.schedule side) x valid
  refine ⟨walk,?_⟩
  rw [colors]
  exact Swap.colorsOf_strict _ _ (G.schedule_pairwise side bi proper)

/-- Convert geometry of graph walks into the concrete ledger condition by
identifying the oriented exchange at its true movement index. -/
theorem schedule_opposite_capacity (G : Graph V) (side : V → Bool)
    (bi : G.Bipartite side) (k23 : G.K23Free) (proper : G.Proper)
    (noSix : ¬ G.HasSix) (deg4 : ∀ v ∈ G.vertices, 4 ≤ G.deg v)
    (cdLocal : G.LocalOppositeCap) (time : Nat) :
    Swap.OppositeCapacity G.vertices (G.schedule side) time (longTailFirst (G.schedule side)) := by
  let S := G.schedule side
  change Swap.OppositeCapacity G.vertices S time (longTailFirst S)
  intro P T e x y eq _ _ pos opp mv send
  have mvy : e.next (Swap.position P y) ≠ Swap.position P y := by
    rw [opp,pos]
    exact Ne.symm mv
  obtain ⟨seven,lo,hi⟩ := Swap.selectedEvents_exchange_index eq mvy send
  have sender := G.ordered_schedule_walk side bi proper y
  have receiver := G.ordered_schedule_walk side bi proper x
  change G.OrderedWalk (Swap.verticesOf S y) at sender
  change G.OrderedWalk (Swap.verticesOf S x) at receiver
  have len : (Swap.verticesOf S y).length = 8 := by rw [Swap.verticesOf_length,seven]
  obtain ⟨w,u,a,b,c,d,z,shape,nd⟩ :=
    G.four_core_seven_trace_shape bi k23 proper noSix deg4 _ len sender.1
      (sender.2.imp (fun h => Nat.ne_of_lt h))
  have witness : ∃ long, Swap.verticesOf S y = namedSeven long w u a b c d z := by
    rcases shape with hw | hw
    · exact ⟨true,hw⟩
    · exact ⟨false,hw⟩
  obtain ⟨long,named⟩ := witness
  have hlong := longTailFirst_of_namedSeven nd named
  rw [hlong] at lo hi
  obtain ⟨C,D,hC,hrecv⟩ := Swap.verticesOf_exchange_decomp P T e x mv
  obtain ⟨A,B,hA,hsend⟩ := Swap.verticesOf_exchange_decomp P T e y mvy
  rw [← eq,opp] at hsend
  rw [← eq,← pos] at hrecv
  have namedA := named.symm.trans hsend
  have orderedNamed : G.OrderedWalk (namedSeven long w u a b c d z) := named ▸ sender
  have orderedRecv : G.OrderedWalk (C ++ Swap.position P x :: Swap.position P y :: D) :=
    hrecv ▸ receiver
  have hcap := cdLocal w u a b c d z long A B C D (Swap.position P y) (Swap.position P x)
    nd orderedNamed namedA (by simpa only [hA] using lo) (by simpa only [hA] using hi) orderedRecv
  have hrl : (C ++ Swap.position P x :: Swap.position P y :: D).length =
      (Swap.itinerary S x).length + 1 := by rw [← hrecv,Swap.verticesOf_length]
  refine ⟨by have h := hcap.1; omega,?_⟩
  intro h5
  have h6 := hcap.2 (by omega)
  simpa only [hC] using h6

/-- The outstanding local theorem, with all geometric ambient hypotheses
explicit and no charging predicates in the statement. -/
def FourCoreLocalCD (n : Nat) : Prop :=
  ∀ J : Graph (Vertex n),
    (∀ {u v}, J.adj u v = true → CubeAdjacent u v) →
    J.Proper → ¬ J.HasSix → (∀ v ∈ J.vertices, 4 ≤ J.deg v) →
    J.LocalOppositeCap

/-- The four-core answer conditional only on the two local graph-walk
obligations, with strictness proved for a genuine recolored schedule. -/
theorem cube_four_core_closed_of_local {n : Nat} [DecidableEq (Vertex n)]
    (cdLocal : FourCoreLocalCD n) (G : Graph (Vertex n))
    (cube : ∀ {u v}, G.adj u v = true → CubeAdjacent u v)
    (proper : G.Proper) (noSix : ¬ G.HasSix) (hne : G.vertices ≠ [])
    (deg4 : ∀ v ∈ G.vertices, 4 ≤ G.deg v) : G.degreeSum < 6*G.vertices.length := by
  have bi : G.Bipartite cubeParity := G.cube_bipartite cube
  have k23 : G.K23Free := G.cube_k23Free cube
  by_cases has : ∃ p, p.length = 8 ∧ G.walk p ∧ (G.pathColors p).Nodup
  · obtain ⟨p,hp,hw,hc⟩ := has
    obtain ⟨v,w,edge,degree⟩ := G.four_vertex_of_seven_trace bi k23 proper noSix deg4 p hp hw hc
    obtain ⟨f,P,T,e,inj,eq,_,still,posV,posW,ev,_,short⟩ :=
      G.order_for_short_arrival cubeParity bi proper edge (by omega)
    have hv := (G.ends edge).1
    let H := G.recolor f
    let S := H.schedule cubeParity
    let orient := longTailFirst S
    have hcub : ∀ {u v}, H.adj u v = true → CubeAdjacent u v := fun h => cube h
    have hprop : H.Proper := G.proper_recolor f inj proper
    have hno : ¬ H.HasSix := fun h => noSix ((G.hasSix_recolor_iff f inj).mp h)
    have hdeg : ∀ v ∈ H.vertices, 4 ≤ H.deg v := deg4
    have hb : H.Bipartite cubeParity := H.cube_bipartite hcub
    have hK : H.K23Free := H.cube_k23Free hcub
    have hs (g : Swap (Vertex n)) (hg : g ∈ S) :
        g.left ∈ H.vertices ∧ g.right ∈ H.vertices ∧ g.left ≠ g.right := by
      have ha := ((H.mem_schedule.mp hg).2).1
      exact ⟨(H.ends ha).1,(H.ends ha).2,H.ne_of_adj ha⟩
    have hbd (x : Vertex n) (_ : x ∈ H.vertices) : (Swap.itinerary S x).length ≤ 7 := by
      have hh := H.ordered_schedule_walk cubeParity hb hprop x
      have hh' := H.four_core_trail_le_seven hb hK hprop hno hdeg _ hh.1
        (hh.2.imp (fun h => Nat.ne_of_lt h))
      change (Swap.verticesOf S x).length ≤ 8 at hh'
      rw [Swap.verticesOf_length] at hh'
      omega
    have hcapa : Swap.OppositeCapacity H.vertices S 0 orient :=
      H.schedule_opposite_capacity cubeParity hb hK hprop hno hdeg (cdLocal H hcub hprop hno hdeg) 0
    have hvw := G.ne_of_adj edge
    have move : e.next (Swap.position P v) ≠ Swap.position P v := by
      rw [posV,ev]
      exact Ne.symm hvw
    have other : Swap.position P w = e.next (Swap.position P v) := by rw [posV,posW,ev]
    have silent := Swap.silent_against_first_move (L := H.vertices) (i := 0)
      (orient := orient) eq move other still
    have hslack : ∃ x ∈ H.vertices, (Swap.itinerary S x).length ≤ 4 ∧
        false ∈ Swap.receiptMarks (Swap.chargeRule H.vertices S 0 orient) S 0 x :=
      ⟨v,hv,short,silent⟩
    have hh := Swap.charge_bound_with_silent_move H.vertices H.nodup_vertices S 0 orient hs hbd hcapa hslack
    have count : 2*S.length = G.degreeSum := H.twice_schedule_eq_degreeSum cubeParity hb
    rw [count] at hh
    exact hh
  · apply G.cube_degree_bound_without_seven_trace cube proper hne noSix
    intro p hl hw hc
    exact has ⟨p,hl,hw,hc⟩

theorem cube_edge_bound_of_local {n : Nat} [DecidableEq (Vertex n)]
    (cdLocal : FourCoreLocalCD n) (G : Graph (Vertex n))
    (cube : ∀ {u v}, G.adj u v = true → CubeAdjacent u v)
    (proper : G.Proper) (noSix : ¬ G.HasSix) (hne : G.vertices ≠ []) :
    (G.schedule cubeParity).length ≤ 3*G.vertices.length-1 :=
  cube_global_reduction (cube_four_core_closed_of_local cdLocal) G cube proper noSix hne

theorem cube_hasSix_average_six_of_local {n : Nat} [DecidableEq (Vertex n)]
    (cdLocal : FourCoreLocalCD n) (G : Graph (Vertex n))
    (cube : ∀ {u v}, G.adj u v = true → CubeAdjacent u v)
    (proper : G.Proper) (hne : G.vertices ≠ [])
    (avg : 6*G.vertices.length ≤ G.degreeSum) : G.HasSix := by
  apply Classical.byContradiction
  intro no
  have edge := cube_edge_bound_of_local cdLocal G cube proper no hne
  have count := G.twice_schedule_eq_degreeSum cubeParity (G.cube_bipartite cube)
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ hne
  have size : 0 < G.vertices.length := List.length_pos_of_mem hv
  omega

end Graph
end RainbowSix
