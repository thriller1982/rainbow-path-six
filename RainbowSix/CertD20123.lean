import RainbowSix.CertStar201
import RainbowSix.CertD20123Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d20123 : fillStar 20 (starColors true) (seven 20 true)
    (fun s => oppositePlan s (sevenRoute 20 true) 2 (dPlan 20 true 2 3)) = false := by
  rw [fillStar_eq_any]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  have hs := coveredStar201 hs
  simp only [enumeratedStar201, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds20123x0)
  · exact Bool.noConfusion (h.symm.trans ds20123x1)
  · exact Bool.noConfusion (h.symm.trans ds20123x2)
  · exact Bool.noConfusion (h.symm.trans ds20123x3)
  · exact Bool.noConfusion (h.symm.trans ds20123x4)
  · exact Bool.noConfusion (h.symm.trans ds20123x5)
  · exact Bool.noConfusion (h.symm.trans ds20123x6)
  · exact Bool.noConfusion (h.symm.trans ds20123x7)
  · exact Bool.noConfusion (h.symm.trans ds20123x8)
  · exact Bool.noConfusion (h.symm.trans ds20123x9)
  · exact Bool.noConfusion (h.symm.trans ds20123x10)
  · exact Bool.noConfusion (h.symm.trans ds20123x11)
  · exact Bool.noConfusion (h.symm.trans ds20123x12)
  · exact Bool.noConfusion (h.symm.trans ds20123x13)
  · exact Bool.noConfusion (h.symm.trans ds20123x14)
  · exact Bool.noConfusion (h.symm.trans ds20123x15)
  · exact Bool.noConfusion (h.symm.trans ds20123x16)
  · exact Bool.noConfusion (h.symm.trans ds20123x17)
  · exact Bool.noConfusion (h.symm.trans ds20123x18)
  · exact Bool.noConfusion (h.symm.trans ds20123x19)
  · exact Bool.noConfusion (h.symm.trans ds20123x20)
  · exact Bool.noConfusion (h.symm.trans ds20123x21)
  · exact Bool.noConfusion (h.symm.trans ds20123x22)
  · exact Bool.noConfusion (h.symm.trans ds20123x23)
  · exact Bool.noConfusion (h.symm.trans ds20123x24)
  · exact Bool.noConfusion (h.symm.trans ds20123x25)
  · exact Bool.noConfusion (h.symm.trans ds20123x26)
  · exact Bool.noConfusion (h.symm.trans ds20123x27)
  · exact Bool.noConfusion (h.symm.trans ds20123x28)
  · exact Bool.noConfusion (h.symm.trans ds20123x29)
  · exact Bool.noConfusion (h.symm.trans ds20123x30)
  · exact Bool.noConfusion (h.symm.trans ds20123x31)
  · exact Bool.noConfusion (h.symm.trans ds20123x32)
  · exact Bool.noConfusion (h.symm.trans ds20123x33)
  · exact Bool.noConfusion (h.symm.trans ds20123x34)
  · exact Bool.noConfusion (h.symm.trans ds20123x35)
  · exact Bool.noConfusion (h.symm.trans ds20123x36)
  · exact Bool.noConfusion (h.symm.trans ds20123x37)
  · exact Bool.noConfusion (h.symm.trans ds20123x38)
  · exact Bool.noConfusion (h.symm.trans ds20123x39)
  · exact Bool.noConfusion (h.symm.trans ds20123x40)
  · exact Bool.noConfusion (h.symm.trans ds20123x41)
  · exact Bool.noConfusion (h.symm.trans ds20123x42)
  · exact Bool.noConfusion (h.symm.trans ds20123x43)
  · exact Bool.noConfusion (h.symm.trans ds20123x44)
  · exact Bool.noConfusion (h.symm.trans ds20123x45)
  · exact Bool.noConfusion (h.symm.trans ds20123x46)
  · exact Bool.noConfusion (h.symm.trans ds20123x47)
  · exact Bool.noConfusion (h.symm.trans ds20123x48)
  · exact Bool.noConfusion (h.symm.trans ds20123x49)
  · exact Bool.noConfusion (h.symm.trans ds20123x50)
  · exact Bool.noConfusion (h.symm.trans ds20123x51)
  · exact Bool.noConfusion (h.symm.trans ds20123x52)
  · exact Bool.noConfusion (h.symm.trans ds20123x53)
  · exact Bool.noConfusion (h.symm.trans ds20123x54)
  · exact Bool.noConfusion (h.symm.trans ds20123x55)
  · exact Bool.noConfusion (h.symm.trans ds20123x56)
  · exact Bool.noConfusion (h.symm.trans ds20123x57)
  · exact Bool.noConfusion (h.symm.trans ds20123x58)
  · exact Bool.noConfusion (h.symm.trans ds20123x59)
  · exact Bool.noConfusion (h.symm.trans ds20123x60)
  · exact Bool.noConfusion (h.symm.trans ds20123x61)
  · exact Bool.noConfusion (h.symm.trans ds20123x62)
  · exact Bool.noConfusion (h.symm.trans ds20123x63)
  · exact Bool.noConfusion (h.symm.trans ds20123x64)
  · exact Bool.noConfusion (h.symm.trans ds20123x65)
  · exact Bool.noConfusion (h.symm.trans ds20123x66)
  · exact Bool.noConfusion (h.symm.trans ds20123x67)
  · exact Bool.noConfusion (h.symm.trans ds20123x68)
  · exact Bool.noConfusion (h.symm.trans ds20123x69)
  · exact Bool.noConfusion (h.symm.trans ds20123x70)
  · exact Bool.noConfusion (h.symm.trans ds20123x71)
  · exact Bool.noConfusion (h.symm.trans ds20123x72)

end RainbowSix.Cert
