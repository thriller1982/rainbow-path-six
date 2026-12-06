import RainbowSix.CertStar51
import RainbowSix.CertD5123Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d5123 : fillStar 5 (starColors true) (seven 5 true)
    (fun s => oppositePlan s (sevenRoute 5 true) 2 (dPlan 5 true 2 3)) = false := by
  rw [fillStar_eq_any, actualStar51]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar51, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds5123x0)
  · exact Bool.noConfusion (h.symm.trans ds5123x1)
  · exact Bool.noConfusion (h.symm.trans ds5123x2)
  · exact Bool.noConfusion (h.symm.trans ds5123x3)
  · exact Bool.noConfusion (h.symm.trans ds5123x4)
  · exact Bool.noConfusion (h.symm.trans ds5123x5)
  · exact Bool.noConfusion (h.symm.trans ds5123x6)
  · exact Bool.noConfusion (h.symm.trans ds5123x7)
  · exact Bool.noConfusion (h.symm.trans ds5123x8)
  · exact Bool.noConfusion (h.symm.trans ds5123x9)
  · exact Bool.noConfusion (h.symm.trans ds5123x10)
  · exact Bool.noConfusion (h.symm.trans ds5123x11)
  · exact Bool.noConfusion (h.symm.trans ds5123x12)
  · exact Bool.noConfusion (h.symm.trans ds5123x13)
  · exact Bool.noConfusion (h.symm.trans ds5123x14)
  · exact Bool.noConfusion (h.symm.trans ds5123x15)
  · exact Bool.noConfusion (h.symm.trans ds5123x16)
  · exact Bool.noConfusion (h.symm.trans ds5123x17)
  · exact Bool.noConfusion (h.symm.trans ds5123x18)
  · exact Bool.noConfusion (h.symm.trans ds5123x19)

end RainbowSix.Cert
