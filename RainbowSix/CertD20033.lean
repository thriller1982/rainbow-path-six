import RainbowSix.CertStar200
import RainbowSix.CertD20033Part1
import RainbowSix.CertD20033Part2
import RainbowSix.CertD20033Part3
import RainbowSix.CertD20033Part4
import RainbowSix.CertD20033Part5
import RainbowSix.CertD20033Part6

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d20033 : fillStar 20 (starColors false) (seven 20 false)
    (fun s => oppositePlan s (sevenRoute 20 false) 3 (dPlan 20 false 3 3)) = false := by
  rw [fillStar_eq_any]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  have hs := coveredStar200 hs
  simp only [enumeratedStar200, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds20033x0)
  · exact Bool.noConfusion (h.symm.trans ds20033x1)
  · exact Bool.noConfusion (h.symm.trans ds20033x2)
  · exact Bool.noConfusion (h.symm.trans ds20033x3)
  · exact Bool.noConfusion (h.symm.trans ds20033x4)
  · exact Bool.noConfusion (h.symm.trans ds20033x5)
  · exact Bool.noConfusion (h.symm.trans ds20033x6)
  · exact Bool.noConfusion (h.symm.trans ds20033x7)
  · exact Bool.noConfusion (h.symm.trans ds20033x8)
  · exact Bool.noConfusion (h.symm.trans ds20033x9)
  · exact Bool.noConfusion (h.symm.trans ds20033x10)
  · exact Bool.noConfusion (h.symm.trans ds20033x11)
  · exact Bool.noConfusion (h.symm.trans ds20033x12)
  · exact Bool.noConfusion (h.symm.trans ds20033x13)
  · exact Bool.noConfusion (h.symm.trans ds20033x14)
  · exact Bool.noConfusion (h.symm.trans ds20033x15)
  · exact Bool.noConfusion (h.symm.trans ds20033x16)
  · exact Bool.noConfusion (h.symm.trans ds20033x17)
  · exact Bool.noConfusion (h.symm.trans ds20033x18)
  · exact Bool.noConfusion (h.symm.trans ds20033x19)
  · exact Bool.noConfusion (h.symm.trans ds20033x20)
  · exact Bool.noConfusion (h.symm.trans ds20033x21)
  · exact Bool.noConfusion (h.symm.trans ds20033x22)
  · exact Bool.noConfusion (h.symm.trans ds20033x23)
  · exact Bool.noConfusion (h.symm.trans ds20033x24)
  · exact Bool.noConfusion (h.symm.trans ds20033x25)
  · exact Bool.noConfusion (h.symm.trans ds20033x26)
  · exact Bool.noConfusion (h.symm.trans ds20033x27)
  · exact Bool.noConfusion (h.symm.trans ds20033x28)
  · exact Bool.noConfusion (h.symm.trans ds20033x29)
  · exact Bool.noConfusion (h.symm.trans ds20033x30)
  · exact Bool.noConfusion (h.symm.trans ds20033x31)
  · exact Bool.noConfusion (h.symm.trans ds20033x32)
  · exact Bool.noConfusion (h.symm.trans ds20033x33)
  · exact Bool.noConfusion (h.symm.trans ds20033x34)
  · exact Bool.noConfusion (h.symm.trans ds20033x35)
  · exact Bool.noConfusion (h.symm.trans ds20033x36)
  · exact Bool.noConfusion (h.symm.trans ds20033x37)
  · exact Bool.noConfusion (h.symm.trans ds20033x38)
  · exact Bool.noConfusion (h.symm.trans ds20033x39)
  · exact Bool.noConfusion (h.symm.trans ds20033x40)
  · exact Bool.noConfusion (h.symm.trans ds20033x41)
  · exact Bool.noConfusion (h.symm.trans ds20033x42)
  · exact Bool.noConfusion (h.symm.trans ds20033x43)
  · exact Bool.noConfusion (h.symm.trans ds20033x44)
  · exact Bool.noConfusion (h.symm.trans ds20033x45)
  · exact Bool.noConfusion (h.symm.trans ds20033x46)
  · exact Bool.noConfusion (h.symm.trans ds20033x47)
  · exact Bool.noConfusion (h.symm.trans ds20033x48)
  · exact Bool.noConfusion (h.symm.trans ds20033x49)
  · exact Bool.noConfusion (h.symm.trans ds20033x50)
  · exact Bool.noConfusion (h.symm.trans ds20033x51)
  · exact Bool.noConfusion (h.symm.trans ds20033x52)
  · exact Bool.noConfusion (h.symm.trans ds20033x53)
  · exact Bool.noConfusion (h.symm.trans ds20033x54)
  · exact Bool.noConfusion (h.symm.trans ds20033x55)
  · exact Bool.noConfusion (h.symm.trans ds20033x56)
  · exact Bool.noConfusion (h.symm.trans ds20033x57)
  · exact Bool.noConfusion (h.symm.trans ds20033x58)
  · exact Bool.noConfusion (h.symm.trans ds20033x59)
  · exact Bool.noConfusion (h.symm.trans ds20033x60)
  · exact Bool.noConfusion (h.symm.trans ds20033x61)
  · exact Bool.noConfusion (h.symm.trans ds20033x62)
  · exact Bool.noConfusion (h.symm.trans ds20033x63)
  · exact Bool.noConfusion (h.symm.trans ds20033x64)
  · exact Bool.noConfusion (h.symm.trans ds20033x65)
  · exact Bool.noConfusion (h.symm.trans ds20033x66)
  · exact Bool.noConfusion (h.symm.trans ds20033x67)
  · exact Bool.noConfusion (h.symm.trans ds20033x68)
  · exact Bool.noConfusion (h.symm.trans ds20033x69)
  · exact Bool.noConfusion (h.symm.trans ds20033x70)
  · exact Bool.noConfusion (h.symm.trans ds20033x71)
  · exact Bool.noConfusion (h.symm.trans ds20033x72)

end RainbowSix.Cert
