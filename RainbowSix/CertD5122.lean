import RainbowSix.CertStar51
import RainbowSix.CertD5122Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d5122 : fillStar 5 (starColors true) (seven 5 true)
    (fun s => oppositePlan s (sevenRoute 5 true) 2 (dPlan 5 true 2 2)) = false := by
  rw [fillStar_eq_any, actualStar51]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar51, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds5122x0)
  · exact Bool.noConfusion (h.symm.trans ds5122x1)
  · exact Bool.noConfusion (h.symm.trans ds5122x2)
  · exact Bool.noConfusion (h.symm.trans ds5122x3)
  · exact Bool.noConfusion (h.symm.trans ds5122x4)
  · exact Bool.noConfusion (h.symm.trans ds5122x5)
  · exact Bool.noConfusion (h.symm.trans ds5122x6)
  · exact Bool.noConfusion (h.symm.trans ds5122x7)
  · exact Bool.noConfusion (h.symm.trans ds5122x8)
  · exact Bool.noConfusion (h.symm.trans ds5122x9)
  · exact Bool.noConfusion (h.symm.trans ds5122x10)
  · exact Bool.noConfusion (h.symm.trans ds5122x11)
  · exact Bool.noConfusion (h.symm.trans ds5122x12)
  · exact Bool.noConfusion (h.symm.trans ds5122x13)
  · exact Bool.noConfusion (h.symm.trans ds5122x14)
  · exact Bool.noConfusion (h.symm.trans ds5122x15)
  · exact Bool.noConfusion (h.symm.trans ds5122x16)
  · exact Bool.noConfusion (h.symm.trans ds5122x17)
  · exact Bool.noConfusion (h.symm.trans ds5122x18)
  · exact Bool.noConfusion (h.symm.trans ds5122x19)

end RainbowSix.Cert
