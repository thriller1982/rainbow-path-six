import RainbowSix.CertStar120
import RainbowSix.CertD12032Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d12032 : fillStar 12 (starColors false) (seven 12 false)
    (fun s => oppositePlan s (sevenRoute 12 false) 3 (dPlan 12 false 3 2)) = false := by
  rw [fillStar_eq_any, actualStar120]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar120, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds12032x0)
  · exact Bool.noConfusion (h.symm.trans ds12032x1)
  · exact Bool.noConfusion (h.symm.trans ds12032x2)
  · exact Bool.noConfusion (h.symm.trans ds12032x3)
  · exact Bool.noConfusion (h.symm.trans ds12032x4)
  · exact Bool.noConfusion (h.symm.trans ds12032x5)
  · exact Bool.noConfusion (h.symm.trans ds12032x6)
  · exact Bool.noConfusion (h.symm.trans ds12032x7)
  · exact Bool.noConfusion (h.symm.trans ds12032x8)
  · exact Bool.noConfusion (h.symm.trans ds12032x9)
  · exact Bool.noConfusion (h.symm.trans ds12032x10)
  · exact Bool.noConfusion (h.symm.trans ds12032x11)
  · exact Bool.noConfusion (h.symm.trans ds12032x12)
  · exact Bool.noConfusion (h.symm.trans ds12032x13)
  · exact Bool.noConfusion (h.symm.trans ds12032x14)
  · exact Bool.noConfusion (h.symm.trans ds12032x15)
  · exact Bool.noConfusion (h.symm.trans ds12032x16)
  · exact Bool.noConfusion (h.symm.trans ds12032x17)
  · exact Bool.noConfusion (h.symm.trans ds12032x18)
  · exact Bool.noConfusion (h.symm.trans ds12032x19)
  · exact Bool.noConfusion (h.symm.trans ds12032x20)
  · exact Bool.noConfusion (h.symm.trans ds12032x21)
  · exact Bool.noConfusion (h.symm.trans ds12032x22)
  · exact Bool.noConfusion (h.symm.trans ds12032x23)
  · exact Bool.noConfusion (h.symm.trans ds12032x24)
  · exact Bool.noConfusion (h.symm.trans ds12032x25)
  · exact Bool.noConfusion (h.symm.trans ds12032x26)

end RainbowSix.Cert
