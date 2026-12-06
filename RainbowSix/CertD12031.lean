import RainbowSix.CertStar120
import RainbowSix.CertD12031Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d12031 : fillStar 12 (starColors false) (seven 12 false)
    (fun s => oppositePlan s (sevenRoute 12 false) 3 (dPlan 12 false 3 1)) = false := by
  rw [fillStar_eq_any, actualStar120]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar120, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds12031x0)
  · exact Bool.noConfusion (h.symm.trans ds12031x1)
  · exact Bool.noConfusion (h.symm.trans ds12031x2)
  · exact Bool.noConfusion (h.symm.trans ds12031x3)
  · exact Bool.noConfusion (h.symm.trans ds12031x4)
  · exact Bool.noConfusion (h.symm.trans ds12031x5)
  · exact Bool.noConfusion (h.symm.trans ds12031x6)
  · exact Bool.noConfusion (h.symm.trans ds12031x7)
  · exact Bool.noConfusion (h.symm.trans ds12031x8)
  · exact Bool.noConfusion (h.symm.trans ds12031x9)
  · exact Bool.noConfusion (h.symm.trans ds12031x10)
  · exact Bool.noConfusion (h.symm.trans ds12031x11)
  · exact Bool.noConfusion (h.symm.trans ds12031x12)
  · exact Bool.noConfusion (h.symm.trans ds12031x13)
  · exact Bool.noConfusion (h.symm.trans ds12031x14)
  · exact Bool.noConfusion (h.symm.trans ds12031x15)
  · exact Bool.noConfusion (h.symm.trans ds12031x16)
  · exact Bool.noConfusion (h.symm.trans ds12031x17)
  · exact Bool.noConfusion (h.symm.trans ds12031x18)
  · exact Bool.noConfusion (h.symm.trans ds12031x19)
  · exact Bool.noConfusion (h.symm.trans ds12031x20)
  · exact Bool.noConfusion (h.symm.trans ds12031x21)
  · exact Bool.noConfusion (h.symm.trans ds12031x22)
  · exact Bool.noConfusion (h.symm.trans ds12031x23)
  · exact Bool.noConfusion (h.symm.trans ds12031x24)
  · exact Bool.noConfusion (h.symm.trans ds12031x25)
  · exact Bool.noConfusion (h.symm.trans ds12031x26)

end RainbowSix.Cert
