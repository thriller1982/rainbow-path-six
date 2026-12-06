import RainbowSix.CertStar61
import RainbowSix.CertD6131Part1
import RainbowSix.CertD6131Part2

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d6131 : fillStar 6 (starColors true) (seven 6 true)
    (fun s => oppositePlan s (sevenRoute 6 true) 3 (dPlan 6 true 3 1)) = false := by
  rw [fillStar_eq_any, actualStar61]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar61, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds6131x0)
  · exact Bool.noConfusion (h.symm.trans ds6131x1)
  · exact Bool.noConfusion (h.symm.trans ds6131x2)
  · exact Bool.noConfusion (h.symm.trans ds6131x3)
  · exact Bool.noConfusion (h.symm.trans ds6131x4)
  · exact Bool.noConfusion (h.symm.trans ds6131x5)
  · exact Bool.noConfusion (h.symm.trans ds6131x6)
  · exact Bool.noConfusion (h.symm.trans ds6131x7)
  · exact Bool.noConfusion (h.symm.trans ds6131x8)
  · exact Bool.noConfusion (h.symm.trans ds6131x9)
  · exact Bool.noConfusion (h.symm.trans ds6131x10)
  · exact Bool.noConfusion (h.symm.trans ds6131x11)
  · exact Bool.noConfusion (h.symm.trans ds6131x12)
  · exact Bool.noConfusion (h.symm.trans ds6131x13)
  · exact Bool.noConfusion (h.symm.trans ds6131x14)
  · exact Bool.noConfusion (h.symm.trans ds6131x15)
  · exact Bool.noConfusion (h.symm.trans ds6131x16)
  · exact Bool.noConfusion (h.symm.trans ds6131x17)
  · exact Bool.noConfusion (h.symm.trans ds6131x18)
  · exact Bool.noConfusion (h.symm.trans ds6131x19)

end RainbowSix.Cert
