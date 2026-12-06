import RainbowSix.CertStar60
import RainbowSix.CertD6033Part1
import RainbowSix.CertD6033Part2

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d6033 : fillStar 6 (starColors false) (seven 6 false)
    (fun s => oppositePlan s (sevenRoute 6 false) 3 (dPlan 6 false 3 3)) = false := by
  rw [fillStar_eq_any, actualStar60]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar60, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds6033x0)
  · exact Bool.noConfusion (h.symm.trans ds6033x1)
  · exact Bool.noConfusion (h.symm.trans ds6033x2)
  · exact Bool.noConfusion (h.symm.trans ds6033x3)
  · exact Bool.noConfusion (h.symm.trans ds6033x4)
  · exact Bool.noConfusion (h.symm.trans ds6033x5)
  · exact Bool.noConfusion (h.symm.trans ds6033x6)
  · exact Bool.noConfusion (h.symm.trans ds6033x7)
  · exact Bool.noConfusion (h.symm.trans ds6033x8)
  · exact Bool.noConfusion (h.symm.trans ds6033x9)
  · exact Bool.noConfusion (h.symm.trans ds6033x10)
  · exact Bool.noConfusion (h.symm.trans ds6033x11)
  · exact Bool.noConfusion (h.symm.trans ds6033x12)
  · exact Bool.noConfusion (h.symm.trans ds6033x13)
  · exact Bool.noConfusion (h.symm.trans ds6033x14)
  · exact Bool.noConfusion (h.symm.trans ds6033x15)
  · exact Bool.noConfusion (h.symm.trans ds6033x16)
  · exact Bool.noConfusion (h.symm.trans ds6033x17)
  · exact Bool.noConfusion (h.symm.trans ds6033x18)
  · exact Bool.noConfusion (h.symm.trans ds6033x19)

end RainbowSix.Cert
