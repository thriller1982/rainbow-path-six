import RainbowSix.CertStar50
import RainbowSix.CertD5042Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d5042 : fillStar 5 (starColors false) (seven 5 false)
    (fun s => oppositePlan s (sevenRoute 5 false) 4 (dPlan 5 false 4 2)) = false := by
  rw [fillStar_eq_any, actualStar50]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar50, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds5042x0)
  · exact Bool.noConfusion (h.symm.trans ds5042x1)
  · exact Bool.noConfusion (h.symm.trans ds5042x2)
  · exact Bool.noConfusion (h.symm.trans ds5042x3)
  · exact Bool.noConfusion (h.symm.trans ds5042x4)
  · exact Bool.noConfusion (h.symm.trans ds5042x5)
  · exact Bool.noConfusion (h.symm.trans ds5042x6)
  · exact Bool.noConfusion (h.symm.trans ds5042x7)
  · exact Bool.noConfusion (h.symm.trans ds5042x8)
  · exact Bool.noConfusion (h.symm.trans ds5042x9)
  · exact Bool.noConfusion (h.symm.trans ds5042x10)
  · exact Bool.noConfusion (h.symm.trans ds5042x11)
  · exact Bool.noConfusion (h.symm.trans ds5042x12)
  · exact Bool.noConfusion (h.symm.trans ds5042x13)
  · exact Bool.noConfusion (h.symm.trans ds5042x14)
  · exact Bool.noConfusion (h.symm.trans ds5042x15)
  · exact Bool.noConfusion (h.symm.trans ds5042x16)
  · exact Bool.noConfusion (h.symm.trans ds5042x17)
  · exact Bool.noConfusion (h.symm.trans ds5042x18)
  · exact Bool.noConfusion (h.symm.trans ds5042x19)

end RainbowSix.Cert
