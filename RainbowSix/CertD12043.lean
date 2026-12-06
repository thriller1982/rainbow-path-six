import RainbowSix.CertStar120
import RainbowSix.CertD12043Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d12043 : fillStar 12 (starColors false) (seven 12 false)
    (fun s => oppositePlan s (sevenRoute 12 false) 4 (dPlan 12 false 4 3)) = false := by
  rw [fillStar_eq_any, actualStar120]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar120, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds12043x0)
  · exact Bool.noConfusion (h.symm.trans ds12043x1)
  · exact Bool.noConfusion (h.symm.trans ds12043x2)
  · exact Bool.noConfusion (h.symm.trans ds12043x3)
  · exact Bool.noConfusion (h.symm.trans ds12043x4)
  · exact Bool.noConfusion (h.symm.trans ds12043x5)
  · exact Bool.noConfusion (h.symm.trans ds12043x6)
  · exact Bool.noConfusion (h.symm.trans ds12043x7)
  · exact Bool.noConfusion (h.symm.trans ds12043x8)
  · exact Bool.noConfusion (h.symm.trans ds12043x9)
  · exact Bool.noConfusion (h.symm.trans ds12043x10)
  · exact Bool.noConfusion (h.symm.trans ds12043x11)
  · exact Bool.noConfusion (h.symm.trans ds12043x12)
  · exact Bool.noConfusion (h.symm.trans ds12043x13)
  · exact Bool.noConfusion (h.symm.trans ds12043x14)
  · exact Bool.noConfusion (h.symm.trans ds12043x15)
  · exact Bool.noConfusion (h.symm.trans ds12043x16)
  · exact Bool.noConfusion (h.symm.trans ds12043x17)
  · exact Bool.noConfusion (h.symm.trans ds12043x18)
  · exact Bool.noConfusion (h.symm.trans ds12043x19)
  · exact Bool.noConfusion (h.symm.trans ds12043x20)
  · exact Bool.noConfusion (h.symm.trans ds12043x21)
  · exact Bool.noConfusion (h.symm.trans ds12043x22)
  · exact Bool.noConfusion (h.symm.trans ds12043x23)
  · exact Bool.noConfusion (h.symm.trans ds12043x24)
  · exact Bool.noConfusion (h.symm.trans ds12043x25)
  · exact Bool.noConfusion (h.symm.trans ds12043x26)

end RainbowSix.Cert
