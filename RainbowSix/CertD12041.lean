import RainbowSix.CertStar120
import RainbowSix.CertD12041Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d12041 : fillStar 12 (starColors false) (seven 12 false)
    (fun s => oppositePlan s (sevenRoute 12 false) 4 (dPlan 12 false 4 1)) = false := by
  rw [fillStar_eq_any, actualStar120]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar120, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds12041x0)
  · exact Bool.noConfusion (h.symm.trans ds12041x1)
  · exact Bool.noConfusion (h.symm.trans ds12041x2)
  · exact Bool.noConfusion (h.symm.trans ds12041x3)
  · exact Bool.noConfusion (h.symm.trans ds12041x4)
  · exact Bool.noConfusion (h.symm.trans ds12041x5)
  · exact Bool.noConfusion (h.symm.trans ds12041x6)
  · exact Bool.noConfusion (h.symm.trans ds12041x7)
  · exact Bool.noConfusion (h.symm.trans ds12041x8)
  · exact Bool.noConfusion (h.symm.trans ds12041x9)
  · exact Bool.noConfusion (h.symm.trans ds12041x10)
  · exact Bool.noConfusion (h.symm.trans ds12041x11)
  · exact Bool.noConfusion (h.symm.trans ds12041x12)
  · exact Bool.noConfusion (h.symm.trans ds12041x13)
  · exact Bool.noConfusion (h.symm.trans ds12041x14)
  · exact Bool.noConfusion (h.symm.trans ds12041x15)
  · exact Bool.noConfusion (h.symm.trans ds12041x16)
  · exact Bool.noConfusion (h.symm.trans ds12041x17)
  · exact Bool.noConfusion (h.symm.trans ds12041x18)
  · exact Bool.noConfusion (h.symm.trans ds12041x19)
  · exact Bool.noConfusion (h.symm.trans ds12041x20)
  · exact Bool.noConfusion (h.symm.trans ds12041x21)
  · exact Bool.noConfusion (h.symm.trans ds12041x22)
  · exact Bool.noConfusion (h.symm.trans ds12041x23)
  · exact Bool.noConfusion (h.symm.trans ds12041x24)
  · exact Bool.noConfusion (h.symm.trans ds12041x25)
  · exact Bool.noConfusion (h.symm.trans ds12041x26)

end RainbowSix.Cert
