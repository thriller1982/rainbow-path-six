import RainbowSix.CertStar200
import RainbowSix.CertD20043Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d20043 : fillStar 20 (starColors false) (seven 20 false)
    (fun s => oppositePlan s (sevenRoute 20 false) 4 (dPlan 20 false 4 3)) = false := by
  rw [fillStar_eq_any]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  have hs := coveredStar200 hs
  simp only [enumeratedStar200, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds20043x0)
  · exact Bool.noConfusion (h.symm.trans ds20043x1)
  · exact Bool.noConfusion (h.symm.trans ds20043x2)
  · exact Bool.noConfusion (h.symm.trans ds20043x3)
  · exact Bool.noConfusion (h.symm.trans ds20043x4)
  · exact Bool.noConfusion (h.symm.trans ds20043x5)
  · exact Bool.noConfusion (h.symm.trans ds20043x6)
  · exact Bool.noConfusion (h.symm.trans ds20043x7)
  · exact Bool.noConfusion (h.symm.trans ds20043x8)
  · exact Bool.noConfusion (h.symm.trans ds20043x9)
  · exact Bool.noConfusion (h.symm.trans ds20043x10)
  · exact Bool.noConfusion (h.symm.trans ds20043x11)
  · exact Bool.noConfusion (h.symm.trans ds20043x12)
  · exact Bool.noConfusion (h.symm.trans ds20043x13)
  · exact Bool.noConfusion (h.symm.trans ds20043x14)
  · exact Bool.noConfusion (h.symm.trans ds20043x15)
  · exact Bool.noConfusion (h.symm.trans ds20043x16)
  · exact Bool.noConfusion (h.symm.trans ds20043x17)
  · exact Bool.noConfusion (h.symm.trans ds20043x18)
  · exact Bool.noConfusion (h.symm.trans ds20043x19)
  · exact Bool.noConfusion (h.symm.trans ds20043x20)
  · exact Bool.noConfusion (h.symm.trans ds20043x21)
  · exact Bool.noConfusion (h.symm.trans ds20043x22)
  · exact Bool.noConfusion (h.symm.trans ds20043x23)
  · exact Bool.noConfusion (h.symm.trans ds20043x24)
  · exact Bool.noConfusion (h.symm.trans ds20043x25)
  · exact Bool.noConfusion (h.symm.trans ds20043x26)
  · exact Bool.noConfusion (h.symm.trans ds20043x27)
  · exact Bool.noConfusion (h.symm.trans ds20043x28)
  · exact Bool.noConfusion (h.symm.trans ds20043x29)
  · exact Bool.noConfusion (h.symm.trans ds20043x30)
  · exact Bool.noConfusion (h.symm.trans ds20043x31)
  · exact Bool.noConfusion (h.symm.trans ds20043x32)
  · exact Bool.noConfusion (h.symm.trans ds20043x33)
  · exact Bool.noConfusion (h.symm.trans ds20043x34)
  · exact Bool.noConfusion (h.symm.trans ds20043x35)
  · exact Bool.noConfusion (h.symm.trans ds20043x36)
  · exact Bool.noConfusion (h.symm.trans ds20043x37)
  · exact Bool.noConfusion (h.symm.trans ds20043x38)
  · exact Bool.noConfusion (h.symm.trans ds20043x39)
  · exact Bool.noConfusion (h.symm.trans ds20043x40)
  · exact Bool.noConfusion (h.symm.trans ds20043x41)
  · exact Bool.noConfusion (h.symm.trans ds20043x42)
  · exact Bool.noConfusion (h.symm.trans ds20043x43)
  · exact Bool.noConfusion (h.symm.trans ds20043x44)
  · exact Bool.noConfusion (h.symm.trans ds20043x45)
  · exact Bool.noConfusion (h.symm.trans ds20043x46)
  · exact Bool.noConfusion (h.symm.trans ds20043x47)
  · exact Bool.noConfusion (h.symm.trans ds20043x48)
  · exact Bool.noConfusion (h.symm.trans ds20043x49)
  · exact Bool.noConfusion (h.symm.trans ds20043x50)
  · exact Bool.noConfusion (h.symm.trans ds20043x51)
  · exact Bool.noConfusion (h.symm.trans ds20043x52)
  · exact Bool.noConfusion (h.symm.trans ds20043x53)
  · exact Bool.noConfusion (h.symm.trans ds20043x54)
  · exact Bool.noConfusion (h.symm.trans ds20043x55)
  · exact Bool.noConfusion (h.symm.trans ds20043x56)
  · exact Bool.noConfusion (h.symm.trans ds20043x57)
  · exact Bool.noConfusion (h.symm.trans ds20043x58)
  · exact Bool.noConfusion (h.symm.trans ds20043x59)
  · exact Bool.noConfusion (h.symm.trans ds20043x60)
  · exact Bool.noConfusion (h.symm.trans ds20043x61)
  · exact Bool.noConfusion (h.symm.trans ds20043x62)
  · exact Bool.noConfusion (h.symm.trans ds20043x63)
  · exact Bool.noConfusion (h.symm.trans ds20043x64)
  · exact Bool.noConfusion (h.symm.trans ds20043x65)
  · exact Bool.noConfusion (h.symm.trans ds20043x66)
  · exact Bool.noConfusion (h.symm.trans ds20043x67)
  · exact Bool.noConfusion (h.symm.trans ds20043x68)
  · exact Bool.noConfusion (h.symm.trans ds20043x69)
  · exact Bool.noConfusion (h.symm.trans ds20043x70)
  · exact Bool.noConfusion (h.symm.trans ds20043x71)
  · exact Bool.noConfusion (h.symm.trans ds20043x72)

end RainbowSix.Cert
