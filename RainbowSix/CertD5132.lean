import RainbowSix.CertStar51
import RainbowSix.CertD5132Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d5132 : fillStar 5 (starColors true) (seven 5 true)
    (fun s => oppositePlan s (sevenRoute 5 true) 3 (dPlan 5 true 3 2)) = false := by
  rw [fillStar_eq_any, actualStar51]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar51, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds5132x0)
  · exact Bool.noConfusion (h.symm.trans ds5132x1)
  · exact Bool.noConfusion (h.symm.trans ds5132x2)
  · exact Bool.noConfusion (h.symm.trans ds5132x3)
  · exact Bool.noConfusion (h.symm.trans ds5132x4)
  · exact Bool.noConfusion (h.symm.trans ds5132x5)
  · exact Bool.noConfusion (h.symm.trans ds5132x6)
  · exact Bool.noConfusion (h.symm.trans ds5132x7)
  · exact Bool.noConfusion (h.symm.trans ds5132x8)
  · exact Bool.noConfusion (h.symm.trans ds5132x9)
  · exact Bool.noConfusion (h.symm.trans ds5132x10)
  · exact Bool.noConfusion (h.symm.trans ds5132x11)
  · exact Bool.noConfusion (h.symm.trans ds5132x12)
  · exact Bool.noConfusion (h.symm.trans ds5132x13)
  · exact Bool.noConfusion (h.symm.trans ds5132x14)
  · exact Bool.noConfusion (h.symm.trans ds5132x15)
  · exact Bool.noConfusion (h.symm.trans ds5132x16)
  · exact Bool.noConfusion (h.symm.trans ds5132x17)
  · exact Bool.noConfusion (h.symm.trans ds5132x18)
  · exact Bool.noConfusion (h.symm.trans ds5132x19)

end RainbowSix.Cert
