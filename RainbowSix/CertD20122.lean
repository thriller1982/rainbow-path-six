import RainbowSix.CertStar201
import RainbowSix.CertD20122Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d20122 : fillStar 20 (starColors true) (seven 20 true)
    (fun s => oppositePlan s (sevenRoute 20 true) 2 (dPlan 20 true 2 2)) = false := by
  rw [fillStar_eq_any]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  have hs := coveredStar201 hs
  simp only [enumeratedStar201, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds20122x0)
  · exact Bool.noConfusion (h.symm.trans ds20122x1)
  · exact Bool.noConfusion (h.symm.trans ds20122x2)
  · exact Bool.noConfusion (h.symm.trans ds20122x3)
  · exact Bool.noConfusion (h.symm.trans ds20122x4)
  · exact Bool.noConfusion (h.symm.trans ds20122x5)
  · exact Bool.noConfusion (h.symm.trans ds20122x6)
  · exact Bool.noConfusion (h.symm.trans ds20122x7)
  · exact Bool.noConfusion (h.symm.trans ds20122x8)
  · exact Bool.noConfusion (h.symm.trans ds20122x9)
  · exact Bool.noConfusion (h.symm.trans ds20122x10)
  · exact Bool.noConfusion (h.symm.trans ds20122x11)
  · exact Bool.noConfusion (h.symm.trans ds20122x12)
  · exact Bool.noConfusion (h.symm.trans ds20122x13)
  · exact Bool.noConfusion (h.symm.trans ds20122x14)
  · exact Bool.noConfusion (h.symm.trans ds20122x15)
  · exact Bool.noConfusion (h.symm.trans ds20122x16)
  · exact Bool.noConfusion (h.symm.trans ds20122x17)
  · exact Bool.noConfusion (h.symm.trans ds20122x18)
  · exact Bool.noConfusion (h.symm.trans ds20122x19)
  · exact Bool.noConfusion (h.symm.trans ds20122x20)
  · exact Bool.noConfusion (h.symm.trans ds20122x21)
  · exact Bool.noConfusion (h.symm.trans ds20122x22)
  · exact Bool.noConfusion (h.symm.trans ds20122x23)
  · exact Bool.noConfusion (h.symm.trans ds20122x24)
  · exact Bool.noConfusion (h.symm.trans ds20122x25)
  · exact Bool.noConfusion (h.symm.trans ds20122x26)
  · exact Bool.noConfusion (h.symm.trans ds20122x27)
  · exact Bool.noConfusion (h.symm.trans ds20122x28)
  · exact Bool.noConfusion (h.symm.trans ds20122x29)
  · exact Bool.noConfusion (h.symm.trans ds20122x30)
  · exact Bool.noConfusion (h.symm.trans ds20122x31)
  · exact Bool.noConfusion (h.symm.trans ds20122x32)
  · exact Bool.noConfusion (h.symm.trans ds20122x33)
  · exact Bool.noConfusion (h.symm.trans ds20122x34)
  · exact Bool.noConfusion (h.symm.trans ds20122x35)
  · exact Bool.noConfusion (h.symm.trans ds20122x36)
  · exact Bool.noConfusion (h.symm.trans ds20122x37)
  · exact Bool.noConfusion (h.symm.trans ds20122x38)
  · exact Bool.noConfusion (h.symm.trans ds20122x39)
  · exact Bool.noConfusion (h.symm.trans ds20122x40)
  · exact Bool.noConfusion (h.symm.trans ds20122x41)
  · exact Bool.noConfusion (h.symm.trans ds20122x42)
  · exact Bool.noConfusion (h.symm.trans ds20122x43)
  · exact Bool.noConfusion (h.symm.trans ds20122x44)
  · exact Bool.noConfusion (h.symm.trans ds20122x45)
  · exact Bool.noConfusion (h.symm.trans ds20122x46)
  · exact Bool.noConfusion (h.symm.trans ds20122x47)
  · exact Bool.noConfusion (h.symm.trans ds20122x48)
  · exact Bool.noConfusion (h.symm.trans ds20122x49)
  · exact Bool.noConfusion (h.symm.trans ds20122x50)
  · exact Bool.noConfusion (h.symm.trans ds20122x51)
  · exact Bool.noConfusion (h.symm.trans ds20122x52)
  · exact Bool.noConfusion (h.symm.trans ds20122x53)
  · exact Bool.noConfusion (h.symm.trans ds20122x54)
  · exact Bool.noConfusion (h.symm.trans ds20122x55)
  · exact Bool.noConfusion (h.symm.trans ds20122x56)
  · exact Bool.noConfusion (h.symm.trans ds20122x57)
  · exact Bool.noConfusion (h.symm.trans ds20122x58)
  · exact Bool.noConfusion (h.symm.trans ds20122x59)
  · exact Bool.noConfusion (h.symm.trans ds20122x60)
  · exact Bool.noConfusion (h.symm.trans ds20122x61)
  · exact Bool.noConfusion (h.symm.trans ds20122x62)
  · exact Bool.noConfusion (h.symm.trans ds20122x63)
  · exact Bool.noConfusion (h.symm.trans ds20122x64)
  · exact Bool.noConfusion (h.symm.trans ds20122x65)
  · exact Bool.noConfusion (h.symm.trans ds20122x66)
  · exact Bool.noConfusion (h.symm.trans ds20122x67)
  · exact Bool.noConfusion (h.symm.trans ds20122x68)
  · exact Bool.noConfusion (h.symm.trans ds20122x69)
  · exact Bool.noConfusion (h.symm.trans ds20122x70)
  · exact Bool.noConfusion (h.symm.trans ds20122x71)
  · exact Bool.noConfusion (h.symm.trans ds20122x72)

end RainbowSix.Cert
