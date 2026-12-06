import RainbowSix.CertStar200
import RainbowSix.CertD20042Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d20042 : fillStar 20 (starColors false) (seven 20 false)
    (fun s => oppositePlan s (sevenRoute 20 false) 4 (dPlan 20 false 4 2)) = false := by
  rw [fillStar_eq_any]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  have hs := coveredStar200 hs
  simp only [enumeratedStar200, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds20042x0)
  · exact Bool.noConfusion (h.symm.trans ds20042x1)
  · exact Bool.noConfusion (h.symm.trans ds20042x2)
  · exact Bool.noConfusion (h.symm.trans ds20042x3)
  · exact Bool.noConfusion (h.symm.trans ds20042x4)
  · exact Bool.noConfusion (h.symm.trans ds20042x5)
  · exact Bool.noConfusion (h.symm.trans ds20042x6)
  · exact Bool.noConfusion (h.symm.trans ds20042x7)
  · exact Bool.noConfusion (h.symm.trans ds20042x8)
  · exact Bool.noConfusion (h.symm.trans ds20042x9)
  · exact Bool.noConfusion (h.symm.trans ds20042x10)
  · exact Bool.noConfusion (h.symm.trans ds20042x11)
  · exact Bool.noConfusion (h.symm.trans ds20042x12)
  · exact Bool.noConfusion (h.symm.trans ds20042x13)
  · exact Bool.noConfusion (h.symm.trans ds20042x14)
  · exact Bool.noConfusion (h.symm.trans ds20042x15)
  · exact Bool.noConfusion (h.symm.trans ds20042x16)
  · exact Bool.noConfusion (h.symm.trans ds20042x17)
  · exact Bool.noConfusion (h.symm.trans ds20042x18)
  · exact Bool.noConfusion (h.symm.trans ds20042x19)
  · exact Bool.noConfusion (h.symm.trans ds20042x20)
  · exact Bool.noConfusion (h.symm.trans ds20042x21)
  · exact Bool.noConfusion (h.symm.trans ds20042x22)
  · exact Bool.noConfusion (h.symm.trans ds20042x23)
  · exact Bool.noConfusion (h.symm.trans ds20042x24)
  · exact Bool.noConfusion (h.symm.trans ds20042x25)
  · exact Bool.noConfusion (h.symm.trans ds20042x26)
  · exact Bool.noConfusion (h.symm.trans ds20042x27)
  · exact Bool.noConfusion (h.symm.trans ds20042x28)
  · exact Bool.noConfusion (h.symm.trans ds20042x29)
  · exact Bool.noConfusion (h.symm.trans ds20042x30)
  · exact Bool.noConfusion (h.symm.trans ds20042x31)
  · exact Bool.noConfusion (h.symm.trans ds20042x32)
  · exact Bool.noConfusion (h.symm.trans ds20042x33)
  · exact Bool.noConfusion (h.symm.trans ds20042x34)
  · exact Bool.noConfusion (h.symm.trans ds20042x35)
  · exact Bool.noConfusion (h.symm.trans ds20042x36)
  · exact Bool.noConfusion (h.symm.trans ds20042x37)
  · exact Bool.noConfusion (h.symm.trans ds20042x38)
  · exact Bool.noConfusion (h.symm.trans ds20042x39)
  · exact Bool.noConfusion (h.symm.trans ds20042x40)
  · exact Bool.noConfusion (h.symm.trans ds20042x41)
  · exact Bool.noConfusion (h.symm.trans ds20042x42)
  · exact Bool.noConfusion (h.symm.trans ds20042x43)
  · exact Bool.noConfusion (h.symm.trans ds20042x44)
  · exact Bool.noConfusion (h.symm.trans ds20042x45)
  · exact Bool.noConfusion (h.symm.trans ds20042x46)
  · exact Bool.noConfusion (h.symm.trans ds20042x47)
  · exact Bool.noConfusion (h.symm.trans ds20042x48)
  · exact Bool.noConfusion (h.symm.trans ds20042x49)
  · exact Bool.noConfusion (h.symm.trans ds20042x50)
  · exact Bool.noConfusion (h.symm.trans ds20042x51)
  · exact Bool.noConfusion (h.symm.trans ds20042x52)
  · exact Bool.noConfusion (h.symm.trans ds20042x53)
  · exact Bool.noConfusion (h.symm.trans ds20042x54)
  · exact Bool.noConfusion (h.symm.trans ds20042x55)
  · exact Bool.noConfusion (h.symm.trans ds20042x56)
  · exact Bool.noConfusion (h.symm.trans ds20042x57)
  · exact Bool.noConfusion (h.symm.trans ds20042x58)
  · exact Bool.noConfusion (h.symm.trans ds20042x59)
  · exact Bool.noConfusion (h.symm.trans ds20042x60)
  · exact Bool.noConfusion (h.symm.trans ds20042x61)
  · exact Bool.noConfusion (h.symm.trans ds20042x62)
  · exact Bool.noConfusion (h.symm.trans ds20042x63)
  · exact Bool.noConfusion (h.symm.trans ds20042x64)
  · exact Bool.noConfusion (h.symm.trans ds20042x65)
  · exact Bool.noConfusion (h.symm.trans ds20042x66)
  · exact Bool.noConfusion (h.symm.trans ds20042x67)
  · exact Bool.noConfusion (h.symm.trans ds20042x68)
  · exact Bool.noConfusion (h.symm.trans ds20042x69)
  · exact Bool.noConfusion (h.symm.trans ds20042x70)
  · exact Bool.noConfusion (h.symm.trans ds20042x71)
  · exact Bool.noConfusion (h.symm.trans ds20042x72)

end RainbowSix.Cert
