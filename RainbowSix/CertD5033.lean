import RainbowSix.CertStar50
import RainbowSix.CertD5033Part1
import RainbowSix.CertD5033Part2

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d5033 : fillStar 5 (starColors false) (seven 5 false)
    (fun s => oppositePlan s (sevenRoute 5 false) 3 (dPlan 5 false 3 3)) = false := by
  rw [fillStar_eq_any, actualStar50]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar50, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds5033x0)
  · exact Bool.noConfusion (h.symm.trans ds5033x1)
  · exact Bool.noConfusion (h.symm.trans ds5033x2)
  · exact Bool.noConfusion (h.symm.trans ds5033x3)
  · exact Bool.noConfusion (h.symm.trans ds5033x4)
  · exact Bool.noConfusion (h.symm.trans ds5033x5)
  · exact Bool.noConfusion (h.symm.trans ds5033x6)
  · exact Bool.noConfusion (h.symm.trans ds5033x7)
  · exact Bool.noConfusion (h.symm.trans ds5033x8)
  · exact Bool.noConfusion (h.symm.trans ds5033x9)
  · exact Bool.noConfusion (h.symm.trans ds5033x10)
  · exact Bool.noConfusion (h.symm.trans ds5033x11)
  · exact Bool.noConfusion (h.symm.trans ds5033x12)
  · exact Bool.noConfusion (h.symm.trans ds5033x13)
  · exact Bool.noConfusion (h.symm.trans ds5033x14)
  · exact Bool.noConfusion (h.symm.trans ds5033x15)
  · exact Bool.noConfusion (h.symm.trans ds5033x16)
  · exact Bool.noConfusion (h.symm.trans ds5033x17)
  · exact Bool.noConfusion (h.symm.trans ds5033x18)
  · exact Bool.noConfusion (h.symm.trans ds5033x19)

end RainbowSix.Cert
