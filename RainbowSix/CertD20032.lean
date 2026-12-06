import RainbowSix.CertStar200
import RainbowSix.CertD20032Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d20032 : fillStar 20 (starColors false) (seven 20 false)
    (fun s => oppositePlan s (sevenRoute 20 false) 3 (dPlan 20 false 3 2)) = false := by
  rw [fillStar_eq_any]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  have hs := coveredStar200 hs
  simp only [enumeratedStar200, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds20032x0)
  · exact Bool.noConfusion (h.symm.trans ds20032x1)
  · exact Bool.noConfusion (h.symm.trans ds20032x2)
  · exact Bool.noConfusion (h.symm.trans ds20032x3)
  · exact Bool.noConfusion (h.symm.trans ds20032x4)
  · exact Bool.noConfusion (h.symm.trans ds20032x5)
  · exact Bool.noConfusion (h.symm.trans ds20032x6)
  · exact Bool.noConfusion (h.symm.trans ds20032x7)
  · exact Bool.noConfusion (h.symm.trans ds20032x8)
  · exact Bool.noConfusion (h.symm.trans ds20032x9)
  · exact Bool.noConfusion (h.symm.trans ds20032x10)
  · exact Bool.noConfusion (h.symm.trans ds20032x11)
  · exact Bool.noConfusion (h.symm.trans ds20032x12)
  · exact Bool.noConfusion (h.symm.trans ds20032x13)
  · exact Bool.noConfusion (h.symm.trans ds20032x14)
  · exact Bool.noConfusion (h.symm.trans ds20032x15)
  · exact Bool.noConfusion (h.symm.trans ds20032x16)
  · exact Bool.noConfusion (h.symm.trans ds20032x17)
  · exact Bool.noConfusion (h.symm.trans ds20032x18)
  · exact Bool.noConfusion (h.symm.trans ds20032x19)
  · exact Bool.noConfusion (h.symm.trans ds20032x20)
  · exact Bool.noConfusion (h.symm.trans ds20032x21)
  · exact Bool.noConfusion (h.symm.trans ds20032x22)
  · exact Bool.noConfusion (h.symm.trans ds20032x23)
  · exact Bool.noConfusion (h.symm.trans ds20032x24)
  · exact Bool.noConfusion (h.symm.trans ds20032x25)
  · exact Bool.noConfusion (h.symm.trans ds20032x26)
  · exact Bool.noConfusion (h.symm.trans ds20032x27)
  · exact Bool.noConfusion (h.symm.trans ds20032x28)
  · exact Bool.noConfusion (h.symm.trans ds20032x29)
  · exact Bool.noConfusion (h.symm.trans ds20032x30)
  · exact Bool.noConfusion (h.symm.trans ds20032x31)
  · exact Bool.noConfusion (h.symm.trans ds20032x32)
  · exact Bool.noConfusion (h.symm.trans ds20032x33)
  · exact Bool.noConfusion (h.symm.trans ds20032x34)
  · exact Bool.noConfusion (h.symm.trans ds20032x35)
  · exact Bool.noConfusion (h.symm.trans ds20032x36)
  · exact Bool.noConfusion (h.symm.trans ds20032x37)
  · exact Bool.noConfusion (h.symm.trans ds20032x38)
  · exact Bool.noConfusion (h.symm.trans ds20032x39)
  · exact Bool.noConfusion (h.symm.trans ds20032x40)
  · exact Bool.noConfusion (h.symm.trans ds20032x41)
  · exact Bool.noConfusion (h.symm.trans ds20032x42)
  · exact Bool.noConfusion (h.symm.trans ds20032x43)
  · exact Bool.noConfusion (h.symm.trans ds20032x44)
  · exact Bool.noConfusion (h.symm.trans ds20032x45)
  · exact Bool.noConfusion (h.symm.trans ds20032x46)
  · exact Bool.noConfusion (h.symm.trans ds20032x47)
  · exact Bool.noConfusion (h.symm.trans ds20032x48)
  · exact Bool.noConfusion (h.symm.trans ds20032x49)
  · exact Bool.noConfusion (h.symm.trans ds20032x50)
  · exact Bool.noConfusion (h.symm.trans ds20032x51)
  · exact Bool.noConfusion (h.symm.trans ds20032x52)
  · exact Bool.noConfusion (h.symm.trans ds20032x53)
  · exact Bool.noConfusion (h.symm.trans ds20032x54)
  · exact Bool.noConfusion (h.symm.trans ds20032x55)
  · exact Bool.noConfusion (h.symm.trans ds20032x56)
  · exact Bool.noConfusion (h.symm.trans ds20032x57)
  · exact Bool.noConfusion (h.symm.trans ds20032x58)
  · exact Bool.noConfusion (h.symm.trans ds20032x59)
  · exact Bool.noConfusion (h.symm.trans ds20032x60)
  · exact Bool.noConfusion (h.symm.trans ds20032x61)
  · exact Bool.noConfusion (h.symm.trans ds20032x62)
  · exact Bool.noConfusion (h.symm.trans ds20032x63)
  · exact Bool.noConfusion (h.symm.trans ds20032x64)
  · exact Bool.noConfusion (h.symm.trans ds20032x65)
  · exact Bool.noConfusion (h.symm.trans ds20032x66)
  · exact Bool.noConfusion (h.symm.trans ds20032x67)
  · exact Bool.noConfusion (h.symm.trans ds20032x68)
  · exact Bool.noConfusion (h.symm.trans ds20032x69)
  · exact Bool.noConfusion (h.symm.trans ds20032x70)
  · exact Bool.noConfusion (h.symm.trans ds20032x71)
  · exact Bool.noConfusion (h.symm.trans ds20032x72)

end RainbowSix.Cert
