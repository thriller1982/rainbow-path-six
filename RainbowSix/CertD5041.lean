import RainbowSix.CertStar50
import RainbowSix.CertD5041Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d5041 : fillStar 5 (starColors false) (seven 5 false)
    (fun s => oppositePlan s (sevenRoute 5 false) 4 (dPlan 5 false 4 1)) = false := by
  rw [fillStar_eq_any, actualStar50]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar50, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds5041x0)
  · exact Bool.noConfusion (h.symm.trans ds5041x1)
  · exact Bool.noConfusion (h.symm.trans ds5041x2)
  · exact Bool.noConfusion (h.symm.trans ds5041x3)
  · exact Bool.noConfusion (h.symm.trans ds5041x4)
  · exact Bool.noConfusion (h.symm.trans ds5041x5)
  · exact Bool.noConfusion (h.symm.trans ds5041x6)
  · exact Bool.noConfusion (h.symm.trans ds5041x7)
  · exact Bool.noConfusion (h.symm.trans ds5041x8)
  · exact Bool.noConfusion (h.symm.trans ds5041x9)
  · exact Bool.noConfusion (h.symm.trans ds5041x10)
  · exact Bool.noConfusion (h.symm.trans ds5041x11)
  · exact Bool.noConfusion (h.symm.trans ds5041x12)
  · exact Bool.noConfusion (h.symm.trans ds5041x13)
  · exact Bool.noConfusion (h.symm.trans ds5041x14)
  · exact Bool.noConfusion (h.symm.trans ds5041x15)
  · exact Bool.noConfusion (h.symm.trans ds5041x16)
  · exact Bool.noConfusion (h.symm.trans ds5041x17)
  · exact Bool.noConfusion (h.symm.trans ds5041x18)
  · exact Bool.noConfusion (h.symm.trans ds5041x19)

end RainbowSix.Cert
