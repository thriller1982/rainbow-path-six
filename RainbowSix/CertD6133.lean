import RainbowSix.CertStar61
import RainbowSix.CertD6133Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d6133 : fillStar 6 (starColors true) (seven 6 true)
    (fun s => oppositePlan s (sevenRoute 6 true) 3 (dPlan 6 true 3 3)) = false := by
  rw [fillStar_eq_any, actualStar61]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar61, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds6133x0)
  · exact Bool.noConfusion (h.symm.trans ds6133x1)
  · exact Bool.noConfusion (h.symm.trans ds6133x2)
  · exact Bool.noConfusion (h.symm.trans ds6133x3)
  · exact Bool.noConfusion (h.symm.trans ds6133x4)
  · exact Bool.noConfusion (h.symm.trans ds6133x5)
  · exact Bool.noConfusion (h.symm.trans ds6133x6)
  · exact Bool.noConfusion (h.symm.trans ds6133x7)
  · exact Bool.noConfusion (h.symm.trans ds6133x8)
  · exact Bool.noConfusion (h.symm.trans ds6133x9)
  · exact Bool.noConfusion (h.symm.trans ds6133x10)
  · exact Bool.noConfusion (h.symm.trans ds6133x11)
  · exact Bool.noConfusion (h.symm.trans ds6133x12)
  · exact Bool.noConfusion (h.symm.trans ds6133x13)
  · exact Bool.noConfusion (h.symm.trans ds6133x14)
  · exact Bool.noConfusion (h.symm.trans ds6133x15)
  · exact Bool.noConfusion (h.symm.trans ds6133x16)
  · exact Bool.noConfusion (h.symm.trans ds6133x17)
  · exact Bool.noConfusion (h.symm.trans ds6133x18)
  · exact Bool.noConfusion (h.symm.trans ds6133x19)

end RainbowSix.Cert
