import RainbowSix.CertStar50
import RainbowSix.CertD5031Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d5031 : fillStar 5 (starColors false) (seven 5 false)
    (fun s => oppositePlan s (sevenRoute 5 false) 3 (dPlan 5 false 3 1)) = false := by
  rw [fillStar_eq_any, actualStar50]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar50, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds5031x0)
  · exact Bool.noConfusion (h.symm.trans ds5031x1)
  · exact Bool.noConfusion (h.symm.trans ds5031x2)
  · exact Bool.noConfusion (h.symm.trans ds5031x3)
  · exact Bool.noConfusion (h.symm.trans ds5031x4)
  · exact Bool.noConfusion (h.symm.trans ds5031x5)
  · exact Bool.noConfusion (h.symm.trans ds5031x6)
  · exact Bool.noConfusion (h.symm.trans ds5031x7)
  · exact Bool.noConfusion (h.symm.trans ds5031x8)
  · exact Bool.noConfusion (h.symm.trans ds5031x9)
  · exact Bool.noConfusion (h.symm.trans ds5031x10)
  · exact Bool.noConfusion (h.symm.trans ds5031x11)
  · exact Bool.noConfusion (h.symm.trans ds5031x12)
  · exact Bool.noConfusion (h.symm.trans ds5031x13)
  · exact Bool.noConfusion (h.symm.trans ds5031x14)
  · exact Bool.noConfusion (h.symm.trans ds5031x15)
  · exact Bool.noConfusion (h.symm.trans ds5031x16)
  · exact Bool.noConfusion (h.symm.trans ds5031x17)
  · exact Bool.noConfusion (h.symm.trans ds5031x18)
  · exact Bool.noConfusion (h.symm.trans ds5031x19)

end RainbowSix.Cert
