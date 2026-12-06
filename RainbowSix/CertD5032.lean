import RainbowSix.CertStar50
import RainbowSix.CertD5032Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d5032 : fillStar 5 (starColors false) (seven 5 false)
    (fun s => oppositePlan s (sevenRoute 5 false) 3 (dPlan 5 false 3 2)) = false := by
  rw [fillStar_eq_any, actualStar50]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar50, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds5032x0)
  · exact Bool.noConfusion (h.symm.trans ds5032x1)
  · exact Bool.noConfusion (h.symm.trans ds5032x2)
  · exact Bool.noConfusion (h.symm.trans ds5032x3)
  · exact Bool.noConfusion (h.symm.trans ds5032x4)
  · exact Bool.noConfusion (h.symm.trans ds5032x5)
  · exact Bool.noConfusion (h.symm.trans ds5032x6)
  · exact Bool.noConfusion (h.symm.trans ds5032x7)
  · exact Bool.noConfusion (h.symm.trans ds5032x8)
  · exact Bool.noConfusion (h.symm.trans ds5032x9)
  · exact Bool.noConfusion (h.symm.trans ds5032x10)
  · exact Bool.noConfusion (h.symm.trans ds5032x11)
  · exact Bool.noConfusion (h.symm.trans ds5032x12)
  · exact Bool.noConfusion (h.symm.trans ds5032x13)
  · exact Bool.noConfusion (h.symm.trans ds5032x14)
  · exact Bool.noConfusion (h.symm.trans ds5032x15)
  · exact Bool.noConfusion (h.symm.trans ds5032x16)
  · exact Bool.noConfusion (h.symm.trans ds5032x17)
  · exact Bool.noConfusion (h.symm.trans ds5032x18)
  · exact Bool.noConfusion (h.symm.trans ds5032x19)

end RainbowSix.Cert
