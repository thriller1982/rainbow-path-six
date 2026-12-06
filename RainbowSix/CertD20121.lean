import RainbowSix.CertStar201
import RainbowSix.CertD20121Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d20121 : fillStar 20 (starColors true) (seven 20 true)
    (fun s => oppositePlan s (sevenRoute 20 true) 2 (dPlan 20 true 2 1)) = false := by
  rw [fillStar_eq_any]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  have hs := coveredStar201 hs
  simp only [enumeratedStar201, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds20121x0)
  · exact Bool.noConfusion (h.symm.trans ds20121x1)
  · exact Bool.noConfusion (h.symm.trans ds20121x2)
  · exact Bool.noConfusion (h.symm.trans ds20121x3)
  · exact Bool.noConfusion (h.symm.trans ds20121x4)
  · exact Bool.noConfusion (h.symm.trans ds20121x5)
  · exact Bool.noConfusion (h.symm.trans ds20121x6)
  · exact Bool.noConfusion (h.symm.trans ds20121x7)
  · exact Bool.noConfusion (h.symm.trans ds20121x8)
  · exact Bool.noConfusion (h.symm.trans ds20121x9)
  · exact Bool.noConfusion (h.symm.trans ds20121x10)
  · exact Bool.noConfusion (h.symm.trans ds20121x11)
  · exact Bool.noConfusion (h.symm.trans ds20121x12)
  · exact Bool.noConfusion (h.symm.trans ds20121x13)
  · exact Bool.noConfusion (h.symm.trans ds20121x14)
  · exact Bool.noConfusion (h.symm.trans ds20121x15)
  · exact Bool.noConfusion (h.symm.trans ds20121x16)
  · exact Bool.noConfusion (h.symm.trans ds20121x17)
  · exact Bool.noConfusion (h.symm.trans ds20121x18)
  · exact Bool.noConfusion (h.symm.trans ds20121x19)
  · exact Bool.noConfusion (h.symm.trans ds20121x20)
  · exact Bool.noConfusion (h.symm.trans ds20121x21)
  · exact Bool.noConfusion (h.symm.trans ds20121x22)
  · exact Bool.noConfusion (h.symm.trans ds20121x23)
  · exact Bool.noConfusion (h.symm.trans ds20121x24)
  · exact Bool.noConfusion (h.symm.trans ds20121x25)
  · exact Bool.noConfusion (h.symm.trans ds20121x26)
  · exact Bool.noConfusion (h.symm.trans ds20121x27)
  · exact Bool.noConfusion (h.symm.trans ds20121x28)
  · exact Bool.noConfusion (h.symm.trans ds20121x29)
  · exact Bool.noConfusion (h.symm.trans ds20121x30)
  · exact Bool.noConfusion (h.symm.trans ds20121x31)
  · exact Bool.noConfusion (h.symm.trans ds20121x32)
  · exact Bool.noConfusion (h.symm.trans ds20121x33)
  · exact Bool.noConfusion (h.symm.trans ds20121x34)
  · exact Bool.noConfusion (h.symm.trans ds20121x35)
  · exact Bool.noConfusion (h.symm.trans ds20121x36)
  · exact Bool.noConfusion (h.symm.trans ds20121x37)
  · exact Bool.noConfusion (h.symm.trans ds20121x38)
  · exact Bool.noConfusion (h.symm.trans ds20121x39)
  · exact Bool.noConfusion (h.symm.trans ds20121x40)
  · exact Bool.noConfusion (h.symm.trans ds20121x41)
  · exact Bool.noConfusion (h.symm.trans ds20121x42)
  · exact Bool.noConfusion (h.symm.trans ds20121x43)
  · exact Bool.noConfusion (h.symm.trans ds20121x44)
  · exact Bool.noConfusion (h.symm.trans ds20121x45)
  · exact Bool.noConfusion (h.symm.trans ds20121x46)
  · exact Bool.noConfusion (h.symm.trans ds20121x47)
  · exact Bool.noConfusion (h.symm.trans ds20121x48)
  · exact Bool.noConfusion (h.symm.trans ds20121x49)
  · exact Bool.noConfusion (h.symm.trans ds20121x50)
  · exact Bool.noConfusion (h.symm.trans ds20121x51)
  · exact Bool.noConfusion (h.symm.trans ds20121x52)
  · exact Bool.noConfusion (h.symm.trans ds20121x53)
  · exact Bool.noConfusion (h.symm.trans ds20121x54)
  · exact Bool.noConfusion (h.symm.trans ds20121x55)
  · exact Bool.noConfusion (h.symm.trans ds20121x56)
  · exact Bool.noConfusion (h.symm.trans ds20121x57)
  · exact Bool.noConfusion (h.symm.trans ds20121x58)
  · exact Bool.noConfusion (h.symm.trans ds20121x59)
  · exact Bool.noConfusion (h.symm.trans ds20121x60)
  · exact Bool.noConfusion (h.symm.trans ds20121x61)
  · exact Bool.noConfusion (h.symm.trans ds20121x62)
  · exact Bool.noConfusion (h.symm.trans ds20121x63)
  · exact Bool.noConfusion (h.symm.trans ds20121x64)
  · exact Bool.noConfusion (h.symm.trans ds20121x65)
  · exact Bool.noConfusion (h.symm.trans ds20121x66)
  · exact Bool.noConfusion (h.symm.trans ds20121x67)
  · exact Bool.noConfusion (h.symm.trans ds20121x68)
  · exact Bool.noConfusion (h.symm.trans ds20121x69)
  · exact Bool.noConfusion (h.symm.trans ds20121x70)
  · exact Bool.noConfusion (h.symm.trans ds20121x71)
  · exact Bool.noConfusion (h.symm.trans ds20121x72)

end RainbowSix.Cert
