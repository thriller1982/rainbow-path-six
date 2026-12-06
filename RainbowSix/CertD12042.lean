import RainbowSix.CertStar120
import RainbowSix.CertD12042Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d12042 : fillStar 12 (starColors false) (seven 12 false)
    (fun s => oppositePlan s (sevenRoute 12 false) 4 (dPlan 12 false 4 2)) = false := by
  rw [fillStar_eq_any, actualStar120]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar120, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds12042x0)
  · exact Bool.noConfusion (h.symm.trans ds12042x1)
  · exact Bool.noConfusion (h.symm.trans ds12042x2)
  · exact Bool.noConfusion (h.symm.trans ds12042x3)
  · exact Bool.noConfusion (h.symm.trans ds12042x4)
  · exact Bool.noConfusion (h.symm.trans ds12042x5)
  · exact Bool.noConfusion (h.symm.trans ds12042x6)
  · exact Bool.noConfusion (h.symm.trans ds12042x7)
  · exact Bool.noConfusion (h.symm.trans ds12042x8)
  · exact Bool.noConfusion (h.symm.trans ds12042x9)
  · exact Bool.noConfusion (h.symm.trans ds12042x10)
  · exact Bool.noConfusion (h.symm.trans ds12042x11)
  · exact Bool.noConfusion (h.symm.trans ds12042x12)
  · exact Bool.noConfusion (h.symm.trans ds12042x13)
  · exact Bool.noConfusion (h.symm.trans ds12042x14)
  · exact Bool.noConfusion (h.symm.trans ds12042x15)
  · exact Bool.noConfusion (h.symm.trans ds12042x16)
  · exact Bool.noConfusion (h.symm.trans ds12042x17)
  · exact Bool.noConfusion (h.symm.trans ds12042x18)
  · exact Bool.noConfusion (h.symm.trans ds12042x19)
  · exact Bool.noConfusion (h.symm.trans ds12042x20)
  · exact Bool.noConfusion (h.symm.trans ds12042x21)
  · exact Bool.noConfusion (h.symm.trans ds12042x22)
  · exact Bool.noConfusion (h.symm.trans ds12042x23)
  · exact Bool.noConfusion (h.symm.trans ds12042x24)
  · exact Bool.noConfusion (h.symm.trans ds12042x25)
  · exact Bool.noConfusion (h.symm.trans ds12042x26)

end RainbowSix.Cert
