import RainbowSix.CertStar200
import RainbowSix.CertD20041Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d20041 : fillStar 20 (starColors false) (seven 20 false)
    (fun s => oppositePlan s (sevenRoute 20 false) 4 (dPlan 20 false 4 1)) = false := by
  rw [fillStar_eq_any]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  have hs := coveredStar200 hs
  simp only [enumeratedStar200, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds20041x0)
  · exact Bool.noConfusion (h.symm.trans ds20041x1)
  · exact Bool.noConfusion (h.symm.trans ds20041x2)
  · exact Bool.noConfusion (h.symm.trans ds20041x3)
  · exact Bool.noConfusion (h.symm.trans ds20041x4)
  · exact Bool.noConfusion (h.symm.trans ds20041x5)
  · exact Bool.noConfusion (h.symm.trans ds20041x6)
  · exact Bool.noConfusion (h.symm.trans ds20041x7)
  · exact Bool.noConfusion (h.symm.trans ds20041x8)
  · exact Bool.noConfusion (h.symm.trans ds20041x9)
  · exact Bool.noConfusion (h.symm.trans ds20041x10)
  · exact Bool.noConfusion (h.symm.trans ds20041x11)
  · exact Bool.noConfusion (h.symm.trans ds20041x12)
  · exact Bool.noConfusion (h.symm.trans ds20041x13)
  · exact Bool.noConfusion (h.symm.trans ds20041x14)
  · exact Bool.noConfusion (h.symm.trans ds20041x15)
  · exact Bool.noConfusion (h.symm.trans ds20041x16)
  · exact Bool.noConfusion (h.symm.trans ds20041x17)
  · exact Bool.noConfusion (h.symm.trans ds20041x18)
  · exact Bool.noConfusion (h.symm.trans ds20041x19)
  · exact Bool.noConfusion (h.symm.trans ds20041x20)
  · exact Bool.noConfusion (h.symm.trans ds20041x21)
  · exact Bool.noConfusion (h.symm.trans ds20041x22)
  · exact Bool.noConfusion (h.symm.trans ds20041x23)
  · exact Bool.noConfusion (h.symm.trans ds20041x24)
  · exact Bool.noConfusion (h.symm.trans ds20041x25)
  · exact Bool.noConfusion (h.symm.trans ds20041x26)
  · exact Bool.noConfusion (h.symm.trans ds20041x27)
  · exact Bool.noConfusion (h.symm.trans ds20041x28)
  · exact Bool.noConfusion (h.symm.trans ds20041x29)
  · exact Bool.noConfusion (h.symm.trans ds20041x30)
  · exact Bool.noConfusion (h.symm.trans ds20041x31)
  · exact Bool.noConfusion (h.symm.trans ds20041x32)
  · exact Bool.noConfusion (h.symm.trans ds20041x33)
  · exact Bool.noConfusion (h.symm.trans ds20041x34)
  · exact Bool.noConfusion (h.symm.trans ds20041x35)
  · exact Bool.noConfusion (h.symm.trans ds20041x36)
  · exact Bool.noConfusion (h.symm.trans ds20041x37)
  · exact Bool.noConfusion (h.symm.trans ds20041x38)
  · exact Bool.noConfusion (h.symm.trans ds20041x39)
  · exact Bool.noConfusion (h.symm.trans ds20041x40)
  · exact Bool.noConfusion (h.symm.trans ds20041x41)
  · exact Bool.noConfusion (h.symm.trans ds20041x42)
  · exact Bool.noConfusion (h.symm.trans ds20041x43)
  · exact Bool.noConfusion (h.symm.trans ds20041x44)
  · exact Bool.noConfusion (h.symm.trans ds20041x45)
  · exact Bool.noConfusion (h.symm.trans ds20041x46)
  · exact Bool.noConfusion (h.symm.trans ds20041x47)
  · exact Bool.noConfusion (h.symm.trans ds20041x48)
  · exact Bool.noConfusion (h.symm.trans ds20041x49)
  · exact Bool.noConfusion (h.symm.trans ds20041x50)
  · exact Bool.noConfusion (h.symm.trans ds20041x51)
  · exact Bool.noConfusion (h.symm.trans ds20041x52)
  · exact Bool.noConfusion (h.symm.trans ds20041x53)
  · exact Bool.noConfusion (h.symm.trans ds20041x54)
  · exact Bool.noConfusion (h.symm.trans ds20041x55)
  · exact Bool.noConfusion (h.symm.trans ds20041x56)
  · exact Bool.noConfusion (h.symm.trans ds20041x57)
  · exact Bool.noConfusion (h.symm.trans ds20041x58)
  · exact Bool.noConfusion (h.symm.trans ds20041x59)
  · exact Bool.noConfusion (h.symm.trans ds20041x60)
  · exact Bool.noConfusion (h.symm.trans ds20041x61)
  · exact Bool.noConfusion (h.symm.trans ds20041x62)
  · exact Bool.noConfusion (h.symm.trans ds20041x63)
  · exact Bool.noConfusion (h.symm.trans ds20041x64)
  · exact Bool.noConfusion (h.symm.trans ds20041x65)
  · exact Bool.noConfusion (h.symm.trans ds20041x66)
  · exact Bool.noConfusion (h.symm.trans ds20041x67)
  · exact Bool.noConfusion (h.symm.trans ds20041x68)
  · exact Bool.noConfusion (h.symm.trans ds20041x69)
  · exact Bool.noConfusion (h.symm.trans ds20041x70)
  · exact Bool.noConfusion (h.symm.trans ds20041x71)
  · exact Bool.noConfusion (h.symm.trans ds20041x72)

end RainbowSix.Cert
