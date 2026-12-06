import RainbowSix.CertStar60
import RainbowSix.CertD6031Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d6031 : fillStar 6 (starColors false) (seven 6 false)
    (fun s => oppositePlan s (sevenRoute 6 false) 3 (dPlan 6 false 3 1)) = false := by
  rw [fillStar_eq_any, actualStar60]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar60, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds6031x0)
  · exact Bool.noConfusion (h.symm.trans ds6031x1)
  · exact Bool.noConfusion (h.symm.trans ds6031x2)
  · exact Bool.noConfusion (h.symm.trans ds6031x3)
  · exact Bool.noConfusion (h.symm.trans ds6031x4)
  · exact Bool.noConfusion (h.symm.trans ds6031x5)
  · exact Bool.noConfusion (h.symm.trans ds6031x6)
  · exact Bool.noConfusion (h.symm.trans ds6031x7)
  · exact Bool.noConfusion (h.symm.trans ds6031x8)
  · exact Bool.noConfusion (h.symm.trans ds6031x9)
  · exact Bool.noConfusion (h.symm.trans ds6031x10)
  · exact Bool.noConfusion (h.symm.trans ds6031x11)
  · exact Bool.noConfusion (h.symm.trans ds6031x12)
  · exact Bool.noConfusion (h.symm.trans ds6031x13)
  · exact Bool.noConfusion (h.symm.trans ds6031x14)
  · exact Bool.noConfusion (h.symm.trans ds6031x15)
  · exact Bool.noConfusion (h.symm.trans ds6031x16)
  · exact Bool.noConfusion (h.symm.trans ds6031x17)
  · exact Bool.noConfusion (h.symm.trans ds6031x18)
  · exact Bool.noConfusion (h.symm.trans ds6031x19)

end RainbowSix.Cert
