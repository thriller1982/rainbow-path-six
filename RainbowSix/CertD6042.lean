import RainbowSix.CertStar60
import RainbowSix.CertD6042Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d6042 : fillStar 6 (starColors false) (seven 6 false)
    (fun s => oppositePlan s (sevenRoute 6 false) 4 (dPlan 6 false 4 2)) = false := by
  rw [fillStar_eq_any, actualStar60]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar60, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds6042x0)
  · exact Bool.noConfusion (h.symm.trans ds6042x1)
  · exact Bool.noConfusion (h.symm.trans ds6042x2)
  · exact Bool.noConfusion (h.symm.trans ds6042x3)
  · exact Bool.noConfusion (h.symm.trans ds6042x4)
  · exact Bool.noConfusion (h.symm.trans ds6042x5)
  · exact Bool.noConfusion (h.symm.trans ds6042x6)
  · exact Bool.noConfusion (h.symm.trans ds6042x7)
  · exact Bool.noConfusion (h.symm.trans ds6042x8)
  · exact Bool.noConfusion (h.symm.trans ds6042x9)
  · exact Bool.noConfusion (h.symm.trans ds6042x10)
  · exact Bool.noConfusion (h.symm.trans ds6042x11)
  · exact Bool.noConfusion (h.symm.trans ds6042x12)
  · exact Bool.noConfusion (h.symm.trans ds6042x13)
  · exact Bool.noConfusion (h.symm.trans ds6042x14)
  · exact Bool.noConfusion (h.symm.trans ds6042x15)
  · exact Bool.noConfusion (h.symm.trans ds6042x16)
  · exact Bool.noConfusion (h.symm.trans ds6042x17)
  · exact Bool.noConfusion (h.symm.trans ds6042x18)
  · exact Bool.noConfusion (h.symm.trans ds6042x19)

end RainbowSix.Cert
