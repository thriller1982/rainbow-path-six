import RainbowSix.CertStar121
import RainbowSix.CertD12131Part1
import RainbowSix.CertD12131Part2

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d12131 : fillStar 12 (starColors true) (seven 12 true)
    (fun s => oppositePlan s (sevenRoute 12 true) 3 (dPlan 12 true 3 1)) = false := by
  rw [fillStar_eq_any, actualStar121]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar121, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds12131x0)
  · exact Bool.noConfusion (h.symm.trans ds12131x1)
  · exact Bool.noConfusion (h.symm.trans ds12131x2)
  · exact Bool.noConfusion (h.symm.trans ds12131x3)
  · exact Bool.noConfusion (h.symm.trans ds12131x4)
  · exact Bool.noConfusion (h.symm.trans ds12131x5)
  · exact Bool.noConfusion (h.symm.trans ds12131x6)
  · exact Bool.noConfusion (h.symm.trans ds12131x7)
  · exact Bool.noConfusion (h.symm.trans ds12131x8)
  · exact Bool.noConfusion (h.symm.trans ds12131x9)
  · exact Bool.noConfusion (h.symm.trans ds12131x10)
  · exact Bool.noConfusion (h.symm.trans ds12131x11)
  · exact Bool.noConfusion (h.symm.trans ds12131x12)
  · exact Bool.noConfusion (h.symm.trans ds12131x13)
  · exact Bool.noConfusion (h.symm.trans ds12131x14)
  · exact Bool.noConfusion (h.symm.trans ds12131x15)
  · exact Bool.noConfusion (h.symm.trans ds12131x16)
  · exact Bool.noConfusion (h.symm.trans ds12131x17)
  · exact Bool.noConfusion (h.symm.trans ds12131x18)
  · exact Bool.noConfusion (h.symm.trans ds12131x19)
  · exact Bool.noConfusion (h.symm.trans ds12131x20)
  · exact Bool.noConfusion (h.symm.trans ds12131x21)
  · exact Bool.noConfusion (h.symm.trans ds12131x22)
  · exact Bool.noConfusion (h.symm.trans ds12131x23)
  · exact Bool.noConfusion (h.symm.trans ds12131x24)
  · exact Bool.noConfusion (h.symm.trans ds12131x25)
  · exact Bool.noConfusion (h.symm.trans ds12131x26)

end RainbowSix.Cert
