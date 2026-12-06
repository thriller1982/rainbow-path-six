import RainbowSix.CertStar201
import RainbowSix.CertD20133Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d20133 : fillStar 20 (starColors true) (seven 20 true)
    (fun s => oppositePlan s (sevenRoute 20 true) 3 (dPlan 20 true 3 3)) = false := by
  rw [fillStar_eq_any]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  have hs := coveredStar201 hs
  simp only [enumeratedStar201, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds20133x0)
  · exact Bool.noConfusion (h.symm.trans ds20133x1)
  · exact Bool.noConfusion (h.symm.trans ds20133x2)
  · exact Bool.noConfusion (h.symm.trans ds20133x3)
  · exact Bool.noConfusion (h.symm.trans ds20133x4)
  · exact Bool.noConfusion (h.symm.trans ds20133x5)
  · exact Bool.noConfusion (h.symm.trans ds20133x6)
  · exact Bool.noConfusion (h.symm.trans ds20133x7)
  · exact Bool.noConfusion (h.symm.trans ds20133x8)
  · exact Bool.noConfusion (h.symm.trans ds20133x9)
  · exact Bool.noConfusion (h.symm.trans ds20133x10)
  · exact Bool.noConfusion (h.symm.trans ds20133x11)
  · exact Bool.noConfusion (h.symm.trans ds20133x12)
  · exact Bool.noConfusion (h.symm.trans ds20133x13)
  · exact Bool.noConfusion (h.symm.trans ds20133x14)
  · exact Bool.noConfusion (h.symm.trans ds20133x15)
  · exact Bool.noConfusion (h.symm.trans ds20133x16)
  · exact Bool.noConfusion (h.symm.trans ds20133x17)
  · exact Bool.noConfusion (h.symm.trans ds20133x18)
  · exact Bool.noConfusion (h.symm.trans ds20133x19)
  · exact Bool.noConfusion (h.symm.trans ds20133x20)
  · exact Bool.noConfusion (h.symm.trans ds20133x21)
  · exact Bool.noConfusion (h.symm.trans ds20133x22)
  · exact Bool.noConfusion (h.symm.trans ds20133x23)
  · exact Bool.noConfusion (h.symm.trans ds20133x24)
  · exact Bool.noConfusion (h.symm.trans ds20133x25)
  · exact Bool.noConfusion (h.symm.trans ds20133x26)
  · exact Bool.noConfusion (h.symm.trans ds20133x27)
  · exact Bool.noConfusion (h.symm.trans ds20133x28)
  · exact Bool.noConfusion (h.symm.trans ds20133x29)
  · exact Bool.noConfusion (h.symm.trans ds20133x30)
  · exact Bool.noConfusion (h.symm.trans ds20133x31)
  · exact Bool.noConfusion (h.symm.trans ds20133x32)
  · exact Bool.noConfusion (h.symm.trans ds20133x33)
  · exact Bool.noConfusion (h.symm.trans ds20133x34)
  · exact Bool.noConfusion (h.symm.trans ds20133x35)
  · exact Bool.noConfusion (h.symm.trans ds20133x36)
  · exact Bool.noConfusion (h.symm.trans ds20133x37)
  · exact Bool.noConfusion (h.symm.trans ds20133x38)
  · exact Bool.noConfusion (h.symm.trans ds20133x39)
  · exact Bool.noConfusion (h.symm.trans ds20133x40)
  · exact Bool.noConfusion (h.symm.trans ds20133x41)
  · exact Bool.noConfusion (h.symm.trans ds20133x42)
  · exact Bool.noConfusion (h.symm.trans ds20133x43)
  · exact Bool.noConfusion (h.symm.trans ds20133x44)
  · exact Bool.noConfusion (h.symm.trans ds20133x45)
  · exact Bool.noConfusion (h.symm.trans ds20133x46)
  · exact Bool.noConfusion (h.symm.trans ds20133x47)
  · exact Bool.noConfusion (h.symm.trans ds20133x48)
  · exact Bool.noConfusion (h.symm.trans ds20133x49)
  · exact Bool.noConfusion (h.symm.trans ds20133x50)
  · exact Bool.noConfusion (h.symm.trans ds20133x51)
  · exact Bool.noConfusion (h.symm.trans ds20133x52)
  · exact Bool.noConfusion (h.symm.trans ds20133x53)
  · exact Bool.noConfusion (h.symm.trans ds20133x54)
  · exact Bool.noConfusion (h.symm.trans ds20133x55)
  · exact Bool.noConfusion (h.symm.trans ds20133x56)
  · exact Bool.noConfusion (h.symm.trans ds20133x57)
  · exact Bool.noConfusion (h.symm.trans ds20133x58)
  · exact Bool.noConfusion (h.symm.trans ds20133x59)
  · exact Bool.noConfusion (h.symm.trans ds20133x60)
  · exact Bool.noConfusion (h.symm.trans ds20133x61)
  · exact Bool.noConfusion (h.symm.trans ds20133x62)
  · exact Bool.noConfusion (h.symm.trans ds20133x63)
  · exact Bool.noConfusion (h.symm.trans ds20133x64)
  · exact Bool.noConfusion (h.symm.trans ds20133x65)
  · exact Bool.noConfusion (h.symm.trans ds20133x66)
  · exact Bool.noConfusion (h.symm.trans ds20133x67)
  · exact Bool.noConfusion (h.symm.trans ds20133x68)
  · exact Bool.noConfusion (h.symm.trans ds20133x69)
  · exact Bool.noConfusion (h.symm.trans ds20133x70)
  · exact Bool.noConfusion (h.symm.trans ds20133x71)
  · exact Bool.noConfusion (h.symm.trans ds20133x72)

end RainbowSix.Cert
