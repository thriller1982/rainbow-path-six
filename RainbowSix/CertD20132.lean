import RainbowSix.CertStar201
import RainbowSix.CertD20132Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d20132 : fillStar 20 (starColors true) (seven 20 true)
    (fun s => oppositePlan s (sevenRoute 20 true) 3 (dPlan 20 true 3 2)) = false := by
  rw [fillStar_eq_any]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  have hs := coveredStar201 hs
  simp only [enumeratedStar201, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds20132x0)
  · exact Bool.noConfusion (h.symm.trans ds20132x1)
  · exact Bool.noConfusion (h.symm.trans ds20132x2)
  · exact Bool.noConfusion (h.symm.trans ds20132x3)
  · exact Bool.noConfusion (h.symm.trans ds20132x4)
  · exact Bool.noConfusion (h.symm.trans ds20132x5)
  · exact Bool.noConfusion (h.symm.trans ds20132x6)
  · exact Bool.noConfusion (h.symm.trans ds20132x7)
  · exact Bool.noConfusion (h.symm.trans ds20132x8)
  · exact Bool.noConfusion (h.symm.trans ds20132x9)
  · exact Bool.noConfusion (h.symm.trans ds20132x10)
  · exact Bool.noConfusion (h.symm.trans ds20132x11)
  · exact Bool.noConfusion (h.symm.trans ds20132x12)
  · exact Bool.noConfusion (h.symm.trans ds20132x13)
  · exact Bool.noConfusion (h.symm.trans ds20132x14)
  · exact Bool.noConfusion (h.symm.trans ds20132x15)
  · exact Bool.noConfusion (h.symm.trans ds20132x16)
  · exact Bool.noConfusion (h.symm.trans ds20132x17)
  · exact Bool.noConfusion (h.symm.trans ds20132x18)
  · exact Bool.noConfusion (h.symm.trans ds20132x19)
  · exact Bool.noConfusion (h.symm.trans ds20132x20)
  · exact Bool.noConfusion (h.symm.trans ds20132x21)
  · exact Bool.noConfusion (h.symm.trans ds20132x22)
  · exact Bool.noConfusion (h.symm.trans ds20132x23)
  · exact Bool.noConfusion (h.symm.trans ds20132x24)
  · exact Bool.noConfusion (h.symm.trans ds20132x25)
  · exact Bool.noConfusion (h.symm.trans ds20132x26)
  · exact Bool.noConfusion (h.symm.trans ds20132x27)
  · exact Bool.noConfusion (h.symm.trans ds20132x28)
  · exact Bool.noConfusion (h.symm.trans ds20132x29)
  · exact Bool.noConfusion (h.symm.trans ds20132x30)
  · exact Bool.noConfusion (h.symm.trans ds20132x31)
  · exact Bool.noConfusion (h.symm.trans ds20132x32)
  · exact Bool.noConfusion (h.symm.trans ds20132x33)
  · exact Bool.noConfusion (h.symm.trans ds20132x34)
  · exact Bool.noConfusion (h.symm.trans ds20132x35)
  · exact Bool.noConfusion (h.symm.trans ds20132x36)
  · exact Bool.noConfusion (h.symm.trans ds20132x37)
  · exact Bool.noConfusion (h.symm.trans ds20132x38)
  · exact Bool.noConfusion (h.symm.trans ds20132x39)
  · exact Bool.noConfusion (h.symm.trans ds20132x40)
  · exact Bool.noConfusion (h.symm.trans ds20132x41)
  · exact Bool.noConfusion (h.symm.trans ds20132x42)
  · exact Bool.noConfusion (h.symm.trans ds20132x43)
  · exact Bool.noConfusion (h.symm.trans ds20132x44)
  · exact Bool.noConfusion (h.symm.trans ds20132x45)
  · exact Bool.noConfusion (h.symm.trans ds20132x46)
  · exact Bool.noConfusion (h.symm.trans ds20132x47)
  · exact Bool.noConfusion (h.symm.trans ds20132x48)
  · exact Bool.noConfusion (h.symm.trans ds20132x49)
  · exact Bool.noConfusion (h.symm.trans ds20132x50)
  · exact Bool.noConfusion (h.symm.trans ds20132x51)
  · exact Bool.noConfusion (h.symm.trans ds20132x52)
  · exact Bool.noConfusion (h.symm.trans ds20132x53)
  · exact Bool.noConfusion (h.symm.trans ds20132x54)
  · exact Bool.noConfusion (h.symm.trans ds20132x55)
  · exact Bool.noConfusion (h.symm.trans ds20132x56)
  · exact Bool.noConfusion (h.symm.trans ds20132x57)
  · exact Bool.noConfusion (h.symm.trans ds20132x58)
  · exact Bool.noConfusion (h.symm.trans ds20132x59)
  · exact Bool.noConfusion (h.symm.trans ds20132x60)
  · exact Bool.noConfusion (h.symm.trans ds20132x61)
  · exact Bool.noConfusion (h.symm.trans ds20132x62)
  · exact Bool.noConfusion (h.symm.trans ds20132x63)
  · exact Bool.noConfusion (h.symm.trans ds20132x64)
  · exact Bool.noConfusion (h.symm.trans ds20132x65)
  · exact Bool.noConfusion (h.symm.trans ds20132x66)
  · exact Bool.noConfusion (h.symm.trans ds20132x67)
  · exact Bool.noConfusion (h.symm.trans ds20132x68)
  · exact Bool.noConfusion (h.symm.trans ds20132x69)
  · exact Bool.noConfusion (h.symm.trans ds20132x70)
  · exact Bool.noConfusion (h.symm.trans ds20132x71)
  · exact Bool.noConfusion (h.symm.trans ds20132x72)

end RainbowSix.Cert
