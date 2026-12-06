import RainbowSix.CertStar121
import RainbowSix.CertD12123Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d12123 : fillStar 12 (starColors true) (seven 12 true)
    (fun s => oppositePlan s (sevenRoute 12 true) 2 (dPlan 12 true 2 3)) = false := by
  rw [fillStar_eq_any, actualStar121]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar121, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds12123x0)
  · exact Bool.noConfusion (h.symm.trans ds12123x1)
  · exact Bool.noConfusion (h.symm.trans ds12123x2)
  · exact Bool.noConfusion (h.symm.trans ds12123x3)
  · exact Bool.noConfusion (h.symm.trans ds12123x4)
  · exact Bool.noConfusion (h.symm.trans ds12123x5)
  · exact Bool.noConfusion (h.symm.trans ds12123x6)
  · exact Bool.noConfusion (h.symm.trans ds12123x7)
  · exact Bool.noConfusion (h.symm.trans ds12123x8)
  · exact Bool.noConfusion (h.symm.trans ds12123x9)
  · exact Bool.noConfusion (h.symm.trans ds12123x10)
  · exact Bool.noConfusion (h.symm.trans ds12123x11)
  · exact Bool.noConfusion (h.symm.trans ds12123x12)
  · exact Bool.noConfusion (h.symm.trans ds12123x13)
  · exact Bool.noConfusion (h.symm.trans ds12123x14)
  · exact Bool.noConfusion (h.symm.trans ds12123x15)
  · exact Bool.noConfusion (h.symm.trans ds12123x16)
  · exact Bool.noConfusion (h.symm.trans ds12123x17)
  · exact Bool.noConfusion (h.symm.trans ds12123x18)
  · exact Bool.noConfusion (h.symm.trans ds12123x19)
  · exact Bool.noConfusion (h.symm.trans ds12123x20)
  · exact Bool.noConfusion (h.symm.trans ds12123x21)
  · exact Bool.noConfusion (h.symm.trans ds12123x22)
  · exact Bool.noConfusion (h.symm.trans ds12123x23)
  · exact Bool.noConfusion (h.symm.trans ds12123x24)
  · exact Bool.noConfusion (h.symm.trans ds12123x25)
  · exact Bool.noConfusion (h.symm.trans ds12123x26)

end RainbowSix.Cert
