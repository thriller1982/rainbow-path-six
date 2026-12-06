import RainbowSix.LocalExclusion

namespace RainbowSix
namespace Graph

/-- All host graph reasoning, including degree peeling and exact strict
deficit, is parameterized only by the explicit finite certificate suite. -/
theorem cube_edge_bound_of_certificates {n : Nat} [DecidableEq (Vertex n)]
    {cPlan dPlan : Nat → Bool → Nat → Nat → List Bool}
    (checked : Cert.FiniteCertificates cPlan dPlan)
    (G : Graph (Vertex n))
    (cube : ∀ {u v}, G.adj u v = true → CubeAdjacent u v)
    (proper : G.Proper) (noSix : ¬ G.HasSix) (hne : G.vertices ≠ []) :
    (G.schedule cubeParity).length ≤ 3 * G.vertices.length - 1 :=
  cube_edge_bound_of_local (Cert.coreLocalCD_of_finite checked) G cube proper noSix hne

theorem cube_hasSix_average_six_of_certificates {n : Nat} [DecidableEq (Vertex n)]
    {cPlan dPlan : Nat → Bool → Nat → Nat → List Bool}
    (checked : Cert.FiniteCertificates cPlan dPlan)
    (G : Graph (Vertex n))
    (cube : ∀ {u v}, G.adj u v = true → CubeAdjacent u v)
    (proper : G.Proper) (hne : G.vertices ≠ [])
    (avg : 6 * G.vertices.length ≤ G.degreeSum) : G.HasSix :=
  cube_hasSix_average_six_of_local (Cert.coreLocalCD_of_finite checked) G cube proper hne avg

end Graph
end RainbowSix
