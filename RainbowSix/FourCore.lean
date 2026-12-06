import RainbowSix.Palette
import RainbowSix.TraceBound
import RainbowSix.StrictOrder

namespace RainbowSix
namespace Graph

variable {V : Type} [DecidableEq V] (G : Graph V)

omit [DecidableEq V] in
/-- A seven-step rainbow trace in a four-core forces its long tip to have
degree exactly four, without a requirement on its color order. -/
theorem four_vertex_of_seven_trace {side : V → Bool}
    (bi : G.Bipartite side) (k23 : G.K23Free) (proper : G.Proper)
    (noSix : ¬ G.HasSix) (hd : ∀ v ∈ G.vertices, 4 ≤ G.deg v)
    (p : List V) (len : p.length = 8) (hw : G.walk p)
    (colors : (G.pathColors p).Nodup) :
    ∃ v w, G.adj v w = true ∧ G.deg w = 4 := by
  obtain ⟨w,u,a,b,c,d,z,shape,nd⟩ :=
    G.four_core_seven_trace_shape bi k23 proper noSix hd p len hw colors
  have named : G.walk [w,u,a,b,c,d,a,z] ∧
      (G.pathColors [w,u,a,b,c,d,a,z]).Nodup := by
    rcases shape with h|h
    · simpa only [h] using And.intro hw colors
    · rw [h] at hw colors
      exact G.reverse_named_seven hw colors
  have S := G.seven_support_of_named_trace nd named.1 named.2
  exact ⟨u,w,S.uw,G.seven_tail_four_core_degree bi k23 proper noSix hd S⟩

/-- Under the seven-step branch, choose a real color order exhibiting the
short chip used for strict discharge. No assumption of the local charge
rules is used to construct the order. -/
theorem four_core_seven_strict_order {side : V → Bool}
    (bi : G.Bipartite side) (k23 : G.K23Free) (proper : G.Proper)
    (noSix : ¬ G.HasSix) (hd : ∀ v ∈ G.vertices, 4 ≤ G.deg v)
    (p : List V) (len : p.length = 8) (hw : G.walk p) (colors : (G.pathColors p).Nodup) :
    ∃ (v w : V) (f : Nat → Nat) (P T : List (Swap V)) (e : Swap V),
      v ∈ G.vertices ∧ w ∈ G.vertices ∧
      (∀ {i j}, f i = f j → i=j) ∧
      (G.recolor f).schedule side = P ++ e :: T ∧
      Swap.itinerary P v = [] ∧ Swap.itinerary P w = [] ∧
      Swap.position P v = v ∧ Swap.position P w = w ∧
      e.next v = w ∧ e.next w = v ∧
      (Swap.itinerary ((G.recolor f).schedule side) v).length ≤ 4 := by
  obtain ⟨v,w,edge,degree⟩ := G.four_vertex_of_seven_trace bi k23 proper noSix hd p len hw colors
  obtain ⟨f,P,T,e,hf,hS,waitV,waitW,posV,posW,ev,ew,short⟩ :=
    G.order_for_short_arrival side bi proper edge (by omega)
  exact ⟨v,w,f,P,T,e,(G.ends edge).1,(G.ends edge).2,hf,hS,waitV,waitW,posV,posW,ev,ew,short⟩

end Graph
end RainbowSix
