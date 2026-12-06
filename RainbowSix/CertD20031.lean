import RainbowSix.CertStar200
import RainbowSix.CertD20031Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d20031 : fillStar 20 (starColors false) (seven 20 false)
    (fun s => oppositePlan s (sevenRoute 20 false) 3 (dPlan 20 false 3 1)) = false := by
  rw [fillStar_eq_any]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  have hs := coveredStar200 hs
  simp only [enumeratedStar200, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds20031x0)
  · exact Bool.noConfusion (h.symm.trans ds20031x1)
  · exact Bool.noConfusion (h.symm.trans ds20031x2)
  · exact Bool.noConfusion (h.symm.trans ds20031x3)
  · exact Bool.noConfusion (h.symm.trans ds20031x4)
  · exact Bool.noConfusion (h.symm.trans ds20031x5)
  · exact Bool.noConfusion (h.symm.trans ds20031x6)
  · exact Bool.noConfusion (h.symm.trans ds20031x7)
  · exact Bool.noConfusion (h.symm.trans ds20031x8)
  · exact Bool.noConfusion (h.symm.trans ds20031x9)
  · exact Bool.noConfusion (h.symm.trans ds20031x10)
  · exact Bool.noConfusion (h.symm.trans ds20031x11)
  · exact Bool.noConfusion (h.symm.trans ds20031x12)
  · exact Bool.noConfusion (h.symm.trans ds20031x13)
  · exact Bool.noConfusion (h.symm.trans ds20031x14)
  · exact Bool.noConfusion (h.symm.trans ds20031x15)
  · exact Bool.noConfusion (h.symm.trans ds20031x16)
  · exact Bool.noConfusion (h.symm.trans ds20031x17)
  · exact Bool.noConfusion (h.symm.trans ds20031x18)
  · exact Bool.noConfusion (h.symm.trans ds20031x19)
  · exact Bool.noConfusion (h.symm.trans ds20031x20)
  · exact Bool.noConfusion (h.symm.trans ds20031x21)
  · exact Bool.noConfusion (h.symm.trans ds20031x22)
  · exact Bool.noConfusion (h.symm.trans ds20031x23)
  · exact Bool.noConfusion (h.symm.trans ds20031x24)
  · exact Bool.noConfusion (h.symm.trans ds20031x25)
  · exact Bool.noConfusion (h.symm.trans ds20031x26)
  · exact Bool.noConfusion (h.symm.trans ds20031x27)
  · exact Bool.noConfusion (h.symm.trans ds20031x28)
  · exact Bool.noConfusion (h.symm.trans ds20031x29)
  · exact Bool.noConfusion (h.symm.trans ds20031x30)
  · exact Bool.noConfusion (h.symm.trans ds20031x31)
  · exact Bool.noConfusion (h.symm.trans ds20031x32)
  · exact Bool.noConfusion (h.symm.trans ds20031x33)
  · exact Bool.noConfusion (h.symm.trans ds20031x34)
  · exact Bool.noConfusion (h.symm.trans ds20031x35)
  · exact Bool.noConfusion (h.symm.trans ds20031x36)
  · exact Bool.noConfusion (h.symm.trans ds20031x37)
  · exact Bool.noConfusion (h.symm.trans ds20031x38)
  · exact Bool.noConfusion (h.symm.trans ds20031x39)
  · exact Bool.noConfusion (h.symm.trans ds20031x40)
  · exact Bool.noConfusion (h.symm.trans ds20031x41)
  · exact Bool.noConfusion (h.symm.trans ds20031x42)
  · exact Bool.noConfusion (h.symm.trans ds20031x43)
  · exact Bool.noConfusion (h.symm.trans ds20031x44)
  · exact Bool.noConfusion (h.symm.trans ds20031x45)
  · exact Bool.noConfusion (h.symm.trans ds20031x46)
  · exact Bool.noConfusion (h.symm.trans ds20031x47)
  · exact Bool.noConfusion (h.symm.trans ds20031x48)
  · exact Bool.noConfusion (h.symm.trans ds20031x49)
  · exact Bool.noConfusion (h.symm.trans ds20031x50)
  · exact Bool.noConfusion (h.symm.trans ds20031x51)
  · exact Bool.noConfusion (h.symm.trans ds20031x52)
  · exact Bool.noConfusion (h.symm.trans ds20031x53)
  · exact Bool.noConfusion (h.symm.trans ds20031x54)
  · exact Bool.noConfusion (h.symm.trans ds20031x55)
  · exact Bool.noConfusion (h.symm.trans ds20031x56)
  · exact Bool.noConfusion (h.symm.trans ds20031x57)
  · exact Bool.noConfusion (h.symm.trans ds20031x58)
  · exact Bool.noConfusion (h.symm.trans ds20031x59)
  · exact Bool.noConfusion (h.symm.trans ds20031x60)
  · exact Bool.noConfusion (h.symm.trans ds20031x61)
  · exact Bool.noConfusion (h.symm.trans ds20031x62)
  · exact Bool.noConfusion (h.symm.trans ds20031x63)
  · exact Bool.noConfusion (h.symm.trans ds20031x64)
  · exact Bool.noConfusion (h.symm.trans ds20031x65)
  · exact Bool.noConfusion (h.symm.trans ds20031x66)
  · exact Bool.noConfusion (h.symm.trans ds20031x67)
  · exact Bool.noConfusion (h.symm.trans ds20031x68)
  · exact Bool.noConfusion (h.symm.trans ds20031x69)
  · exact Bool.noConfusion (h.symm.trans ds20031x70)
  · exact Bool.noConfusion (h.symm.trans ds20031x71)
  · exact Bool.noConfusion (h.symm.trans ds20031x72)

end RainbowSix.Cert
