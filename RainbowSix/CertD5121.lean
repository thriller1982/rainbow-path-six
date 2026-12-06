import RainbowSix.CertStar51
import RainbowSix.CertD5121Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d5121 : fillStar 5 (starColors true) (seven 5 true)
    (fun s => oppositePlan s (sevenRoute 5 true) 2 (dPlan 5 true 2 1)) = false := by
  rw [fillStar_eq_any, actualStar51]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar51, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds5121x0)
  · exact Bool.noConfusion (h.symm.trans ds5121x1)
  · exact Bool.noConfusion (h.symm.trans ds5121x2)
  · exact Bool.noConfusion (h.symm.trans ds5121x3)
  · exact Bool.noConfusion (h.symm.trans ds5121x4)
  · exact Bool.noConfusion (h.symm.trans ds5121x5)
  · exact Bool.noConfusion (h.symm.trans ds5121x6)
  · exact Bool.noConfusion (h.symm.trans ds5121x7)
  · exact Bool.noConfusion (h.symm.trans ds5121x8)
  · exact Bool.noConfusion (h.symm.trans ds5121x9)
  · exact Bool.noConfusion (h.symm.trans ds5121x10)
  · exact Bool.noConfusion (h.symm.trans ds5121x11)
  · exact Bool.noConfusion (h.symm.trans ds5121x12)
  · exact Bool.noConfusion (h.symm.trans ds5121x13)
  · exact Bool.noConfusion (h.symm.trans ds5121x14)
  · exact Bool.noConfusion (h.symm.trans ds5121x15)
  · exact Bool.noConfusion (h.symm.trans ds5121x16)
  · exact Bool.noConfusion (h.symm.trans ds5121x17)
  · exact Bool.noConfusion (h.symm.trans ds5121x18)
  · exact Bool.noConfusion (h.symm.trans ds5121x19)

end RainbowSix.Cert
