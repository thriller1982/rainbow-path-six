import RainbowSix.OppositeCoverage
import RainbowSix.ReceiverFive
import RainbowSix.MainClosure

namespace RainbowSix.Cert

open RainbowSix.Check

theorem finite_opposite_cap (cPlan dPlan : Nat → Bool → Nat → Nat → List Bool)
    (certs : FiniteCertificates cPlan dPlan)
    {n : Nat} [DecidableEq (Vertex n)] (G : Graph (Vertex n))
    (cube : ∀ {x y}, G.adj x y = true → CubeAdjacent x y)
    (hp : G.Proper) (H : ¬ G.HasSix) (deg4 : ∀ v ∈ G.vertices, 4 ≤ G.deg v)
    {a b c d u w z : Vertex n} (S : G.SevenSupport a b c d u w z) (rev : Bool)
    (A B C D : List (Vertex n)) (x y : Vertex n)
    (cut : sevenActualRoute w u a b c d z rev = A ++ x::y::B)
    (center : A.length ∈ innerIndices rev)
    (senderOrdered : G.OrderedWalk (A ++ x::y::B))
    (rcv : G.OrderedWalk (C ++ y::x::D)) :
    (C ++ y::x::D).length ≤ 6 ∧
      ((C ++ y::x::D).length = 6 → C.length = 0 ∨ C.length = 4) := by
  obtain ⟨axes,mask,N⟩ := normalize_seven_cube S.verts (cube S.ab) (cube S.bc) (cube S.cd)
    (cube S.da) (cube S.au) (cube S.uw) (cube S.az)
  have hw : mask ∈ tailEnds := N.mask_cases
  let f := sevenRootColors G w u a b c d z rev
  have R : Realization G a (seven mask rev) axes f := realize_normalized_seven S N rev
  have size := sevenActualRoute_length w u a b c d z rev
  rw [cut] at size
  have ai : A.length < 7 := by
    simp only [List.length_append,List.length_cons] at size
    omega
  have xbound : (sevenRoute mask rev)[A.length]! < 2 ^ (seven mask rev).axes :=
    sevenRoute_mask_bound hw rev (by rw [sevenRoute_length]; omega)
  have ybound : (sevenRoute mask rev)[A.length+1]! < 2 ^ (seven mask rev).axes :=
    sevenRoute_mask_bound hw rev (by rw [sevenRoute_length]; omega)
  have bi : G.Bipartite Graph.cubeParity := G.cube_bipartite cube
  have k23 : G.K23Free := G.cube_k23Free cube
  have cap := G.four_core_trail_le_seven bi k23 hp H deg4
  have noFive (P Q : List (Vertex n)) (path : G.OrderedWalk (P ++ y::x::Q))
      (len : (P ++ y::x::Q).length = 6) (p1 : 1 ≤ P.length) (p3 : P.length ≤ 3) : False := by
    let plan := dPlan mask rev A.length P.length
    obtain ⟨cntC,cntD⟩ := certs.dCounts hw center p1 p3
    have dsize : (dPlan mask rev A.length P.length).count false = Q.length := by
      simp only [List.length_append,List.length_cons] at len
      omega
    let done := fun s => oppositePlan s (sevenRoute mask rev) A.length plan
    have wb : mask < 2 ^ (seven mask rev).axes := by
      have hh := hw
      unfold tailEnds at hh
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> cases rev <;> decide
    have hi : ∀ i ∈ starColors rev, ∃ v, G.adj (decode a axes mask) v = true ∧
        G.color (decode a axes mask) v = f i := by
      rw [N.decode_w]
      exact seven_actual_star bi k23 hp H deg4 S rev
    have yes := fillStar_of_realization hp H (fun h => cube h) mask (starColors rev) done
      R wb (seven_initial_star_nodup rev) (seven_initial_star_bound mask rev)
      (seven_initial_star_absent mask rev hw) hi (by
        intro t ys Rt grow cl keep _ _
        exact oppositePlan_covers N rev hp H (fun h => cube h) A B P Q x y cut
          senderOrdered path plan cntC dsize Rt grow (by rw [cl]; exact Nat.le_refl 7) keep xbound ybound ai)
    have no := certs.dFalse hw center p1 p3
    rw [no] at yes
    contradiction
  have noSix (P Q : List (Vertex n)) (path : G.OrderedWalk (P ++ y::x::Q))
      (len : (P ++ y::x::Q).length = 7) : False := by
    have ⟨lo,up⟩ := G.opposite_positions_six A B P Q x y senderOrdered path size len cap
    have pp : P.length ≤ 5 := by
      simp only [List.length_append,List.length_cons] at len
      omega
    rcases extreme_or_interior rev A.length P.length center pp lo up with inside | ex
    · obtain ⟨P',Q',hord,hlen,hlo,hhi,_⟩ :=
        G.opposite_receiver_five P Q x y path len inside.1 inside.2
      exact noFive P' Q' hord hlen hlo hhi
    · obtain ⟨ct,cf⟩ := certs.cCounts hw center ex
      have cf' : (cPlan mask rev A.length P.length).count false = Q.length := by
        simp only [List.length_append,List.length_cons] at len
        omega
      have yes := oppositePlan_covers N rev hp H (fun h => cube h) A B P Q x y cut
        senderOrdered path _ ct cf' R (Nat.le_refl _) (Nat.le_refl 7)
        (fun _ _ => rfl) xbound ybound ai
      rw [certs.cFalse hw center ex] at yes
      contradiction
  have capR := cap _ rcv.1 (G.orderedWalk_nodup rcv)
  have cap6 : (C ++ y::x::D).length ≤ 6 := by
    by_cases h : (C ++ y::x::D).length = 7
    · exact (noSix C D rcv h).elim
    by_cases hh : (C ++ y::x::D).length = 8
    · obtain ⟨C',D',hord,hlen,_⟩ := G.opposite_receiver_six C D x y rcv hh
      exact (noSix C' D' hord hlen).elim
    omega
  refine ⟨cap6,fun len => ?_⟩
  have jbound : C.length ≤ 4 := by
    simp only [List.length_append,List.length_cons] at len
    omega
  by_cases h : 1 ≤ C.length ∧ C.length ≤ 3
  · exact (noFive C D rcv len h.1 h.2).elim
  · omega

theorem coreLocalCD_of_finite {n : Nat} [DecidableEq (Vertex n)]
    {cPlan dPlan : Nat → Bool → Nat → Nat → List Bool}
    (certs : FiniteCertificates cPlan dPlan) : Graph.FourCoreLocalCD n := by
  intro G cube hp noSix deg w u a b c d z begins A B C D x y nd long cut above below short
  let rev := !begins
  have named : Graph.namedSeven begins w u a b c d z = sevenActualRoute w u a b c d z rev := by
    cases begins <;> rfl
  rw [named] at long cut
  have hforward : G.walk [w,u,a,b,c,d,a,z] ∧ (G.pathColors [w,u,a,b,c,d,a,z]).Nodup := by
    have hn := G.orderedWalk_nodup long
    have hw := long.1
    cases begins
    · change G.walk [z,a,d,c,b,a,u,w] at hw
      change (G.pathColors [z,a,d,c,b,a,u,w]).Nodup at hn
      exact G.reverse_named_seven hw hn
    · exact ⟨hw,hn⟩
  have S := G.seven_support_of_named_trace nd hforward.1 hforward.2
  have central : A.length ∈ innerIndices rev := by
    cases begins <;>
      simp [Swap.firstMarked,rev,innerIndices] at above below ⊢ <;> omega
  exact finite_opposite_cap _ _ certs G (fun h => cube h) hp noSix deg S rev
    A B C D x y cut central (cut ▸ long) short

end RainbowSix.Cert
