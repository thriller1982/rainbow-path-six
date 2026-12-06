import RainbowSix.CertStar60
import RainbowSix.CertD6043Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d6043 : fillStar 6 (starColors false) (seven 6 false)
    (fun s => oppositePlan s (sevenRoute 6 false) 4 (dPlan 6 false 4 3)) = false := by
  rw [fillStar_eq_any, actualStar60]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar60, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds6043x0)
  · exact Bool.noConfusion (h.symm.trans ds6043x1)
  · exact Bool.noConfusion (h.symm.trans ds6043x2)
  · exact Bool.noConfusion (h.symm.trans ds6043x3)
  · exact Bool.noConfusion (h.symm.trans ds6043x4)
  · exact Bool.noConfusion (h.symm.trans ds6043x5)
  · exact Bool.noConfusion (h.symm.trans ds6043x6)
  · exact Bool.noConfusion (h.symm.trans ds6043x7)
  · exact Bool.noConfusion (h.symm.trans ds6043x8)
  · exact Bool.noConfusion (h.symm.trans ds6043x9)
  · exact Bool.noConfusion (h.symm.trans ds6043x10)
  · exact Bool.noConfusion (h.symm.trans ds6043x11)
  · exact Bool.noConfusion (h.symm.trans ds6043x12)
  · exact Bool.noConfusion (h.symm.trans ds6043x13)
  · exact Bool.noConfusion (h.symm.trans ds6043x14)
  · exact Bool.noConfusion (h.symm.trans ds6043x15)
  · exact Bool.noConfusion (h.symm.trans ds6043x16)
  · exact Bool.noConfusion (h.symm.trans ds6043x17)
  · exact Bool.noConfusion (h.symm.trans ds6043x18)
  · exact Bool.noConfusion (h.symm.trans ds6043x19)

end RainbowSix.Cert
