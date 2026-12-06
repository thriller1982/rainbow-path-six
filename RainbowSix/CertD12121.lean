import RainbowSix.CertStar121
import RainbowSix.CertD12121Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d12121 : fillStar 12 (starColors true) (seven 12 true)
    (fun s => oppositePlan s (sevenRoute 12 true) 2 (dPlan 12 true 2 1)) = false := by
  rw [fillStar_eq_any, actualStar121]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar121, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds12121x0)
  · exact Bool.noConfusion (h.symm.trans ds12121x1)
  · exact Bool.noConfusion (h.symm.trans ds12121x2)
  · exact Bool.noConfusion (h.symm.trans ds12121x3)
  · exact Bool.noConfusion (h.symm.trans ds12121x4)
  · exact Bool.noConfusion (h.symm.trans ds12121x5)
  · exact Bool.noConfusion (h.symm.trans ds12121x6)
  · exact Bool.noConfusion (h.symm.trans ds12121x7)
  · exact Bool.noConfusion (h.symm.trans ds12121x8)
  · exact Bool.noConfusion (h.symm.trans ds12121x9)
  · exact Bool.noConfusion (h.symm.trans ds12121x10)
  · exact Bool.noConfusion (h.symm.trans ds12121x11)
  · exact Bool.noConfusion (h.symm.trans ds12121x12)
  · exact Bool.noConfusion (h.symm.trans ds12121x13)
  · exact Bool.noConfusion (h.symm.trans ds12121x14)
  · exact Bool.noConfusion (h.symm.trans ds12121x15)
  · exact Bool.noConfusion (h.symm.trans ds12121x16)
  · exact Bool.noConfusion (h.symm.trans ds12121x17)
  · exact Bool.noConfusion (h.symm.trans ds12121x18)
  · exact Bool.noConfusion (h.symm.trans ds12121x19)
  · exact Bool.noConfusion (h.symm.trans ds12121x20)
  · exact Bool.noConfusion (h.symm.trans ds12121x21)
  · exact Bool.noConfusion (h.symm.trans ds12121x22)
  · exact Bool.noConfusion (h.symm.trans ds12121x23)
  · exact Bool.noConfusion (h.symm.trans ds12121x24)
  · exact Bool.noConfusion (h.symm.trans ds12121x25)
  · exact Bool.noConfusion (h.symm.trans ds12121x26)

end RainbowSix.Cert
