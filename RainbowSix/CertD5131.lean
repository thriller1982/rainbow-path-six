import RainbowSix.CertStar51
import RainbowSix.CertD5131Part1
import RainbowSix.CertD5131Part2

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d5131 : fillStar 5 (starColors true) (seven 5 true)
    (fun s => oppositePlan s (sevenRoute 5 true) 3 (dPlan 5 true 3 1)) = false := by
  rw [fillStar_eq_any, actualStar51]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar51, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds5131x0)
  · exact Bool.noConfusion (h.symm.trans ds5131x1)
  · exact Bool.noConfusion (h.symm.trans ds5131x2)
  · exact Bool.noConfusion (h.symm.trans ds5131x3)
  · exact Bool.noConfusion (h.symm.trans ds5131x4)
  · exact Bool.noConfusion (h.symm.trans ds5131x5)
  · exact Bool.noConfusion (h.symm.trans ds5131x6)
  · exact Bool.noConfusion (h.symm.trans ds5131x7)
  · exact Bool.noConfusion (h.symm.trans ds5131x8)
  · exact Bool.noConfusion (h.symm.trans ds5131x9)
  · exact Bool.noConfusion (h.symm.trans ds5131x10)
  · exact Bool.noConfusion (h.symm.trans ds5131x11)
  · exact Bool.noConfusion (h.symm.trans ds5131x12)
  · exact Bool.noConfusion (h.symm.trans ds5131x13)
  · exact Bool.noConfusion (h.symm.trans ds5131x14)
  · exact Bool.noConfusion (h.symm.trans ds5131x15)
  · exact Bool.noConfusion (h.symm.trans ds5131x16)
  · exact Bool.noConfusion (h.symm.trans ds5131x17)
  · exact Bool.noConfusion (h.symm.trans ds5131x18)
  · exact Bool.noConfusion (h.symm.trans ds5131x19)

end RainbowSix.Cert
