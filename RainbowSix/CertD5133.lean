import RainbowSix.CertStar51
import RainbowSix.CertD5133Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d5133 : fillStar 5 (starColors true) (seven 5 true)
    (fun s => oppositePlan s (sevenRoute 5 true) 3 (dPlan 5 true 3 3)) = false := by
  rw [fillStar_eq_any, actualStar51]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar51, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds5133x0)
  · exact Bool.noConfusion (h.symm.trans ds5133x1)
  · exact Bool.noConfusion (h.symm.trans ds5133x2)
  · exact Bool.noConfusion (h.symm.trans ds5133x3)
  · exact Bool.noConfusion (h.symm.trans ds5133x4)
  · exact Bool.noConfusion (h.symm.trans ds5133x5)
  · exact Bool.noConfusion (h.symm.trans ds5133x6)
  · exact Bool.noConfusion (h.symm.trans ds5133x7)
  · exact Bool.noConfusion (h.symm.trans ds5133x8)
  · exact Bool.noConfusion (h.symm.trans ds5133x9)
  · exact Bool.noConfusion (h.symm.trans ds5133x10)
  · exact Bool.noConfusion (h.symm.trans ds5133x11)
  · exact Bool.noConfusion (h.symm.trans ds5133x12)
  · exact Bool.noConfusion (h.symm.trans ds5133x13)
  · exact Bool.noConfusion (h.symm.trans ds5133x14)
  · exact Bool.noConfusion (h.symm.trans ds5133x15)
  · exact Bool.noConfusion (h.symm.trans ds5133x16)
  · exact Bool.noConfusion (h.symm.trans ds5133x17)
  · exact Bool.noConfusion (h.symm.trans ds5133x18)
  · exact Bool.noConfusion (h.symm.trans ds5133x19)

end RainbowSix.Cert
