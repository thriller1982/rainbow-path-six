import RainbowSix.CertStar61
import RainbowSix.CertD6121Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d6121 : fillStar 6 (starColors true) (seven 6 true)
    (fun s => oppositePlan s (sevenRoute 6 true) 2 (dPlan 6 true 2 1)) = false := by
  rw [fillStar_eq_any, actualStar61]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar61, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds6121x0)
  · exact Bool.noConfusion (h.symm.trans ds6121x1)
  · exact Bool.noConfusion (h.symm.trans ds6121x2)
  · exact Bool.noConfusion (h.symm.trans ds6121x3)
  · exact Bool.noConfusion (h.symm.trans ds6121x4)
  · exact Bool.noConfusion (h.symm.trans ds6121x5)
  · exact Bool.noConfusion (h.symm.trans ds6121x6)
  · exact Bool.noConfusion (h.symm.trans ds6121x7)
  · exact Bool.noConfusion (h.symm.trans ds6121x8)
  · exact Bool.noConfusion (h.symm.trans ds6121x9)
  · exact Bool.noConfusion (h.symm.trans ds6121x10)
  · exact Bool.noConfusion (h.symm.trans ds6121x11)
  · exact Bool.noConfusion (h.symm.trans ds6121x12)
  · exact Bool.noConfusion (h.symm.trans ds6121x13)
  · exact Bool.noConfusion (h.symm.trans ds6121x14)
  · exact Bool.noConfusion (h.symm.trans ds6121x15)
  · exact Bool.noConfusion (h.symm.trans ds6121x16)
  · exact Bool.noConfusion (h.symm.trans ds6121x17)
  · exact Bool.noConfusion (h.symm.trans ds6121x18)
  · exact Bool.noConfusion (h.symm.trans ds6121x19)

end RainbowSix.Cert
