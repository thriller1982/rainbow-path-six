import RainbowSix.CertStar60
import RainbowSix.CertD6032Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d6032 : fillStar 6 (starColors false) (seven 6 false)
    (fun s => oppositePlan s (sevenRoute 6 false) 3 (dPlan 6 false 3 2)) = false := by
  rw [fillStar_eq_any, actualStar60]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar60, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds6032x0)
  · exact Bool.noConfusion (h.symm.trans ds6032x1)
  · exact Bool.noConfusion (h.symm.trans ds6032x2)
  · exact Bool.noConfusion (h.symm.trans ds6032x3)
  · exact Bool.noConfusion (h.symm.trans ds6032x4)
  · exact Bool.noConfusion (h.symm.trans ds6032x5)
  · exact Bool.noConfusion (h.symm.trans ds6032x6)
  · exact Bool.noConfusion (h.symm.trans ds6032x7)
  · exact Bool.noConfusion (h.symm.trans ds6032x8)
  · exact Bool.noConfusion (h.symm.trans ds6032x9)
  · exact Bool.noConfusion (h.symm.trans ds6032x10)
  · exact Bool.noConfusion (h.symm.trans ds6032x11)
  · exact Bool.noConfusion (h.symm.trans ds6032x12)
  · exact Bool.noConfusion (h.symm.trans ds6032x13)
  · exact Bool.noConfusion (h.symm.trans ds6032x14)
  · exact Bool.noConfusion (h.symm.trans ds6032x15)
  · exact Bool.noConfusion (h.symm.trans ds6032x16)
  · exact Bool.noConfusion (h.symm.trans ds6032x17)
  · exact Bool.noConfusion (h.symm.trans ds6032x18)
  · exact Bool.noConfusion (h.symm.trans ds6032x19)

end RainbowSix.Cert
