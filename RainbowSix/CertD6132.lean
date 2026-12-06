import RainbowSix.CertStar61
import RainbowSix.CertD6132Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d6132 : fillStar 6 (starColors true) (seven 6 true)
    (fun s => oppositePlan s (sevenRoute 6 true) 3 (dPlan 6 true 3 2)) = false := by
  rw [fillStar_eq_any, actualStar61]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar61, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds6132x0)
  · exact Bool.noConfusion (h.symm.trans ds6132x1)
  · exact Bool.noConfusion (h.symm.trans ds6132x2)
  · exact Bool.noConfusion (h.symm.trans ds6132x3)
  · exact Bool.noConfusion (h.symm.trans ds6132x4)
  · exact Bool.noConfusion (h.symm.trans ds6132x5)
  · exact Bool.noConfusion (h.symm.trans ds6132x6)
  · exact Bool.noConfusion (h.symm.trans ds6132x7)
  · exact Bool.noConfusion (h.symm.trans ds6132x8)
  · exact Bool.noConfusion (h.symm.trans ds6132x9)
  · exact Bool.noConfusion (h.symm.trans ds6132x10)
  · exact Bool.noConfusion (h.symm.trans ds6132x11)
  · exact Bool.noConfusion (h.symm.trans ds6132x12)
  · exact Bool.noConfusion (h.symm.trans ds6132x13)
  · exact Bool.noConfusion (h.symm.trans ds6132x14)
  · exact Bool.noConfusion (h.symm.trans ds6132x15)
  · exact Bool.noConfusion (h.symm.trans ds6132x16)
  · exact Bool.noConfusion (h.symm.trans ds6132x17)
  · exact Bool.noConfusion (h.symm.trans ds6132x18)
  · exact Bool.noConfusion (h.symm.trans ds6132x19)

end RainbowSix.Cert
