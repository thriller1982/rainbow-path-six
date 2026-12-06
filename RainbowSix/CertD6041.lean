import RainbowSix.CertStar60
import RainbowSix.CertD6041Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d6041 : fillStar 6 (starColors false) (seven 6 false)
    (fun s => oppositePlan s (sevenRoute 6 false) 4 (dPlan 6 false 4 1)) = false := by
  rw [fillStar_eq_any, actualStar60]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar60, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds6041x0)
  · exact Bool.noConfusion (h.symm.trans ds6041x1)
  · exact Bool.noConfusion (h.symm.trans ds6041x2)
  · exact Bool.noConfusion (h.symm.trans ds6041x3)
  · exact Bool.noConfusion (h.symm.trans ds6041x4)
  · exact Bool.noConfusion (h.symm.trans ds6041x5)
  · exact Bool.noConfusion (h.symm.trans ds6041x6)
  · exact Bool.noConfusion (h.symm.trans ds6041x7)
  · exact Bool.noConfusion (h.symm.trans ds6041x8)
  · exact Bool.noConfusion (h.symm.trans ds6041x9)
  · exact Bool.noConfusion (h.symm.trans ds6041x10)
  · exact Bool.noConfusion (h.symm.trans ds6041x11)
  · exact Bool.noConfusion (h.symm.trans ds6041x12)
  · exact Bool.noConfusion (h.symm.trans ds6041x13)
  · exact Bool.noConfusion (h.symm.trans ds6041x14)
  · exact Bool.noConfusion (h.symm.trans ds6041x15)
  · exact Bool.noConfusion (h.symm.trans ds6041x16)
  · exact Bool.noConfusion (h.symm.trans ds6041x17)
  · exact Bool.noConfusion (h.symm.trans ds6041x18)
  · exact Bool.noConfusion (h.symm.trans ds6041x19)

end RainbowSix.Cert
