import RainbowSix.CertStar121
import RainbowSix.CertD12133Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d12133 : fillStar 12 (starColors true) (seven 12 true)
    (fun s => oppositePlan s (sevenRoute 12 true) 3 (dPlan 12 true 3 3)) = false := by
  rw [fillStar_eq_any, actualStar121]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar121, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds12133x0)
  · exact Bool.noConfusion (h.symm.trans ds12133x1)
  · exact Bool.noConfusion (h.symm.trans ds12133x2)
  · exact Bool.noConfusion (h.symm.trans ds12133x3)
  · exact Bool.noConfusion (h.symm.trans ds12133x4)
  · exact Bool.noConfusion (h.symm.trans ds12133x5)
  · exact Bool.noConfusion (h.symm.trans ds12133x6)
  · exact Bool.noConfusion (h.symm.trans ds12133x7)
  · exact Bool.noConfusion (h.symm.trans ds12133x8)
  · exact Bool.noConfusion (h.symm.trans ds12133x9)
  · exact Bool.noConfusion (h.symm.trans ds12133x10)
  · exact Bool.noConfusion (h.symm.trans ds12133x11)
  · exact Bool.noConfusion (h.symm.trans ds12133x12)
  · exact Bool.noConfusion (h.symm.trans ds12133x13)
  · exact Bool.noConfusion (h.symm.trans ds12133x14)
  · exact Bool.noConfusion (h.symm.trans ds12133x15)
  · exact Bool.noConfusion (h.symm.trans ds12133x16)
  · exact Bool.noConfusion (h.symm.trans ds12133x17)
  · exact Bool.noConfusion (h.symm.trans ds12133x18)
  · exact Bool.noConfusion (h.symm.trans ds12133x19)
  · exact Bool.noConfusion (h.symm.trans ds12133x20)
  · exact Bool.noConfusion (h.symm.trans ds12133x21)
  · exact Bool.noConfusion (h.symm.trans ds12133x22)
  · exact Bool.noConfusion (h.symm.trans ds12133x23)
  · exact Bool.noConfusion (h.symm.trans ds12133x24)
  · exact Bool.noConfusion (h.symm.trans ds12133x25)
  · exact Bool.noConfusion (h.symm.trans ds12133x26)

end RainbowSix.Cert
