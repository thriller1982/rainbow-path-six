import RainbowSix.CertStar120
import RainbowSix.CertD12033Part1
import RainbowSix.CertD12033Part2

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d12033 : fillStar 12 (starColors false) (seven 12 false)
    (fun s => oppositePlan s (sevenRoute 12 false) 3 (dPlan 12 false 3 3)) = false := by
  rw [fillStar_eq_any, actualStar120]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar120, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds12033x0)
  · exact Bool.noConfusion (h.symm.trans ds12033x1)
  · exact Bool.noConfusion (h.symm.trans ds12033x2)
  · exact Bool.noConfusion (h.symm.trans ds12033x3)
  · exact Bool.noConfusion (h.symm.trans ds12033x4)
  · exact Bool.noConfusion (h.symm.trans ds12033x5)
  · exact Bool.noConfusion (h.symm.trans ds12033x6)
  · exact Bool.noConfusion (h.symm.trans ds12033x7)
  · exact Bool.noConfusion (h.symm.trans ds12033x8)
  · exact Bool.noConfusion (h.symm.trans ds12033x9)
  · exact Bool.noConfusion (h.symm.trans ds12033x10)
  · exact Bool.noConfusion (h.symm.trans ds12033x11)
  · exact Bool.noConfusion (h.symm.trans ds12033x12)
  · exact Bool.noConfusion (h.symm.trans ds12033x13)
  · exact Bool.noConfusion (h.symm.trans ds12033x14)
  · exact Bool.noConfusion (h.symm.trans ds12033x15)
  · exact Bool.noConfusion (h.symm.trans ds12033x16)
  · exact Bool.noConfusion (h.symm.trans ds12033x17)
  · exact Bool.noConfusion (h.symm.trans ds12033x18)
  · exact Bool.noConfusion (h.symm.trans ds12033x19)
  · exact Bool.noConfusion (h.symm.trans ds12033x20)
  · exact Bool.noConfusion (h.symm.trans ds12033x21)
  · exact Bool.noConfusion (h.symm.trans ds12033x22)
  · exact Bool.noConfusion (h.symm.trans ds12033x23)
  · exact Bool.noConfusion (h.symm.trans ds12033x24)
  · exact Bool.noConfusion (h.symm.trans ds12033x25)
  · exact Bool.noConfusion (h.symm.trans ds12033x26)

end RainbowSix.Cert
