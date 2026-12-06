import RainbowSix.CertFinite
import RainbowSix.MainFromCertificates

namespace RainbowSix
namespace Cert

theorem all_finite_certificates : FiniteCertificates cPlan dPlan :=
  ⟨@cPlan_count, @dPlan_count, @cExtreme_checked, @dRoot_checked⟩

end Cert
namespace Graph

/-- Every finite nonempty properly edge-colored hypercube subgraph
with no six-edge rainbow simple path has at most 3|V|−1 edges. -/
theorem cube_noSix_edge_bound {n : Nat}
    (G : Graph (Vertex n))
    (cube : ∀ {u v}, G.adj u v = true → CubeAdjacent u v)
    (proper : G.Proper) (noSix : ¬ G.HasSix) (hne : G.vertices ≠ []) :
    (G.schedule cubeParity).length ≤ 3 * G.vertices.length - 1 := by
  classical
  exact cube_edge_bound_of_certificates Cert.all_finite_certificates G cube proper noSix hne

/-- The average-degree six case, with no restriction on edge-color reuse
across coordinate axes or on inducedness. -/
theorem cube_avg_six_hasSix {n : Nat}
    (G : Graph (Vertex n))
    (cube : ∀ {u v}, G.adj u v = true → CubeAdjacent u v)
    (proper : G.Proper) (hne : G.vertices ≠ [])
    (avg : 6 * G.vertices.length ≤ G.degreeSum) : G.HasSix := by
  classical
  exact cube_hasSix_average_six_of_certificates Cert.all_finite_certificates G cube proper hne avg

end Graph
end RainbowSix
