import RainbowSix.CertStar50
import RainbowSix.CertD5043Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d5043 : fillStar 5 (starColors false) (seven 5 false)
    (fun s => oppositePlan s (sevenRoute 5 false) 4 (dPlan 5 false 4 3)) = false := by
  rw [fillStar_eq_any, actualStar50]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar50, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds5043x0)
  · exact Bool.noConfusion (h.symm.trans ds5043x1)
  · exact Bool.noConfusion (h.symm.trans ds5043x2)
  · exact Bool.noConfusion (h.symm.trans ds5043x3)
  · exact Bool.noConfusion (h.symm.trans ds5043x4)
  · exact Bool.noConfusion (h.symm.trans ds5043x5)
  · exact Bool.noConfusion (h.symm.trans ds5043x6)
  · exact Bool.noConfusion (h.symm.trans ds5043x7)
  · exact Bool.noConfusion (h.symm.trans ds5043x8)
  · exact Bool.noConfusion (h.symm.trans ds5043x9)
  · exact Bool.noConfusion (h.symm.trans ds5043x10)
  · exact Bool.noConfusion (h.symm.trans ds5043x11)
  · exact Bool.noConfusion (h.symm.trans ds5043x12)
  · exact Bool.noConfusion (h.symm.trans ds5043x13)
  · exact Bool.noConfusion (h.symm.trans ds5043x14)
  · exact Bool.noConfusion (h.symm.trans ds5043x15)
  · exact Bool.noConfusion (h.symm.trans ds5043x16)
  · exact Bool.noConfusion (h.symm.trans ds5043x17)
  · exact Bool.noConfusion (h.symm.trans ds5043x18)
  · exact Bool.noConfusion (h.symm.trans ds5043x19)

end RainbowSix.Cert
