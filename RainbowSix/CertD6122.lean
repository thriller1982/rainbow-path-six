import RainbowSix.CertStar61
import RainbowSix.CertD6122Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d6122 : fillStar 6 (starColors true) (seven 6 true)
    (fun s => oppositePlan s (sevenRoute 6 true) 2 (dPlan 6 true 2 2)) = false := by
  rw [fillStar_eq_any, actualStar61]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar61, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds6122x0)
  · exact Bool.noConfusion (h.symm.trans ds6122x1)
  · exact Bool.noConfusion (h.symm.trans ds6122x2)
  · exact Bool.noConfusion (h.symm.trans ds6122x3)
  · exact Bool.noConfusion (h.symm.trans ds6122x4)
  · exact Bool.noConfusion (h.symm.trans ds6122x5)
  · exact Bool.noConfusion (h.symm.trans ds6122x6)
  · exact Bool.noConfusion (h.symm.trans ds6122x7)
  · exact Bool.noConfusion (h.symm.trans ds6122x8)
  · exact Bool.noConfusion (h.symm.trans ds6122x9)
  · exact Bool.noConfusion (h.symm.trans ds6122x10)
  · exact Bool.noConfusion (h.symm.trans ds6122x11)
  · exact Bool.noConfusion (h.symm.trans ds6122x12)
  · exact Bool.noConfusion (h.symm.trans ds6122x13)
  · exact Bool.noConfusion (h.symm.trans ds6122x14)
  · exact Bool.noConfusion (h.symm.trans ds6122x15)
  · exact Bool.noConfusion (h.symm.trans ds6122x16)
  · exact Bool.noConfusion (h.symm.trans ds6122x17)
  · exact Bool.noConfusion (h.symm.trans ds6122x18)
  · exact Bool.noConfusion (h.symm.trans ds6122x19)

end RainbowSix.Cert
