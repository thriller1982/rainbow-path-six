import RainbowSix.CertStar201
import RainbowSix.CertD20131Part1
import RainbowSix.CertD20131Part2
import RainbowSix.CertD20131Part3
import RainbowSix.CertD20131Part4
import RainbowSix.CertD20131Part5
import RainbowSix.CertD20131Part6

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d20131 : fillStar 20 (starColors true) (seven 20 true)
    (fun s => oppositePlan s (sevenRoute 20 true) 3 (dPlan 20 true 3 1)) = false := by
  rw [fillStar_eq_any]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  have hs := coveredStar201 hs
  simp only [enumeratedStar201, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds20131x0)
  · exact Bool.noConfusion (h.symm.trans ds20131x1)
  · exact Bool.noConfusion (h.symm.trans ds20131x2)
  · exact Bool.noConfusion (h.symm.trans ds20131x3)
  · exact Bool.noConfusion (h.symm.trans ds20131x4)
  · exact Bool.noConfusion (h.symm.trans ds20131x5)
  · exact Bool.noConfusion (h.symm.trans ds20131x6)
  · exact Bool.noConfusion (h.symm.trans ds20131x7)
  · exact Bool.noConfusion (h.symm.trans ds20131x8)
  · exact Bool.noConfusion (h.symm.trans ds20131x9)
  · exact Bool.noConfusion (h.symm.trans ds20131x10)
  · exact Bool.noConfusion (h.symm.trans ds20131x11)
  · exact Bool.noConfusion (h.symm.trans ds20131x12)
  · exact Bool.noConfusion (h.symm.trans ds20131x13)
  · exact Bool.noConfusion (h.symm.trans ds20131x14)
  · exact Bool.noConfusion (h.symm.trans ds20131x15)
  · exact Bool.noConfusion (h.symm.trans ds20131x16)
  · exact Bool.noConfusion (h.symm.trans ds20131x17)
  · exact Bool.noConfusion (h.symm.trans ds20131x18)
  · exact Bool.noConfusion (h.symm.trans ds20131x19)
  · exact Bool.noConfusion (h.symm.trans ds20131x20)
  · exact Bool.noConfusion (h.symm.trans ds20131x21)
  · exact Bool.noConfusion (h.symm.trans ds20131x22)
  · exact Bool.noConfusion (h.symm.trans ds20131x23)
  · exact Bool.noConfusion (h.symm.trans ds20131x24)
  · exact Bool.noConfusion (h.symm.trans ds20131x25)
  · exact Bool.noConfusion (h.symm.trans ds20131x26)
  · exact Bool.noConfusion (h.symm.trans ds20131x27)
  · exact Bool.noConfusion (h.symm.trans ds20131x28)
  · exact Bool.noConfusion (h.symm.trans ds20131x29)
  · exact Bool.noConfusion (h.symm.trans ds20131x30)
  · exact Bool.noConfusion (h.symm.trans ds20131x31)
  · exact Bool.noConfusion (h.symm.trans ds20131x32)
  · exact Bool.noConfusion (h.symm.trans ds20131x33)
  · exact Bool.noConfusion (h.symm.trans ds20131x34)
  · exact Bool.noConfusion (h.symm.trans ds20131x35)
  · exact Bool.noConfusion (h.symm.trans ds20131x36)
  · exact Bool.noConfusion (h.symm.trans ds20131x37)
  · exact Bool.noConfusion (h.symm.trans ds20131x38)
  · exact Bool.noConfusion (h.symm.trans ds20131x39)
  · exact Bool.noConfusion (h.symm.trans ds20131x40)
  · exact Bool.noConfusion (h.symm.trans ds20131x41)
  · exact Bool.noConfusion (h.symm.trans ds20131x42)
  · exact Bool.noConfusion (h.symm.trans ds20131x43)
  · exact Bool.noConfusion (h.symm.trans ds20131x44)
  · exact Bool.noConfusion (h.symm.trans ds20131x45)
  · exact Bool.noConfusion (h.symm.trans ds20131x46)
  · exact Bool.noConfusion (h.symm.trans ds20131x47)
  · exact Bool.noConfusion (h.symm.trans ds20131x48)
  · exact Bool.noConfusion (h.symm.trans ds20131x49)
  · exact Bool.noConfusion (h.symm.trans ds20131x50)
  · exact Bool.noConfusion (h.symm.trans ds20131x51)
  · exact Bool.noConfusion (h.symm.trans ds20131x52)
  · exact Bool.noConfusion (h.symm.trans ds20131x53)
  · exact Bool.noConfusion (h.symm.trans ds20131x54)
  · exact Bool.noConfusion (h.symm.trans ds20131x55)
  · exact Bool.noConfusion (h.symm.trans ds20131x56)
  · exact Bool.noConfusion (h.symm.trans ds20131x57)
  · exact Bool.noConfusion (h.symm.trans ds20131x58)
  · exact Bool.noConfusion (h.symm.trans ds20131x59)
  · exact Bool.noConfusion (h.symm.trans ds20131x60)
  · exact Bool.noConfusion (h.symm.trans ds20131x61)
  · exact Bool.noConfusion (h.symm.trans ds20131x62)
  · exact Bool.noConfusion (h.symm.trans ds20131x63)
  · exact Bool.noConfusion (h.symm.trans ds20131x64)
  · exact Bool.noConfusion (h.symm.trans ds20131x65)
  · exact Bool.noConfusion (h.symm.trans ds20131x66)
  · exact Bool.noConfusion (h.symm.trans ds20131x67)
  · exact Bool.noConfusion (h.symm.trans ds20131x68)
  · exact Bool.noConfusion (h.symm.trans ds20131x69)
  · exact Bool.noConfusion (h.symm.trans ds20131x70)
  · exact Bool.noConfusion (h.symm.trans ds20131x71)
  · exact Bool.noConfusion (h.symm.trans ds20131x72)

end RainbowSix.Cert
