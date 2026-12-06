import RainbowSix.CertStar121
import RainbowSix.CertD12122Part1

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem d12122 : fillStar 12 (starColors true) (seven 12 true)
    (fun s => oppositePlan s (sevenRoute 12 true) 2 (dPlan 12 true 2 2)) = false := by
  rw [fillStar_eq_any, actualStar121]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  simp only [enumeratedStar121, List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bool.noConfusion (h.symm.trans ds12122x0)
  · exact Bool.noConfusion (h.symm.trans ds12122x1)
  · exact Bool.noConfusion (h.symm.trans ds12122x2)
  · exact Bool.noConfusion (h.symm.trans ds12122x3)
  · exact Bool.noConfusion (h.symm.trans ds12122x4)
  · exact Bool.noConfusion (h.symm.trans ds12122x5)
  · exact Bool.noConfusion (h.symm.trans ds12122x6)
  · exact Bool.noConfusion (h.symm.trans ds12122x7)
  · exact Bool.noConfusion (h.symm.trans ds12122x8)
  · exact Bool.noConfusion (h.symm.trans ds12122x9)
  · exact Bool.noConfusion (h.symm.trans ds12122x10)
  · exact Bool.noConfusion (h.symm.trans ds12122x11)
  · exact Bool.noConfusion (h.symm.trans ds12122x12)
  · exact Bool.noConfusion (h.symm.trans ds12122x13)
  · exact Bool.noConfusion (h.symm.trans ds12122x14)
  · exact Bool.noConfusion (h.symm.trans ds12122x15)
  · exact Bool.noConfusion (h.symm.trans ds12122x16)
  · exact Bool.noConfusion (h.symm.trans ds12122x17)
  · exact Bool.noConfusion (h.symm.trans ds12122x18)
  · exact Bool.noConfusion (h.symm.trans ds12122x19)
  · exact Bool.noConfusion (h.symm.trans ds12122x20)
  · exact Bool.noConfusion (h.symm.trans ds12122x21)
  · exact Bool.noConfusion (h.symm.trans ds12122x22)
  · exact Bool.noConfusion (h.symm.trans ds12122x23)
  · exact Bool.noConfusion (h.symm.trans ds12122x24)
  · exact Bool.noConfusion (h.symm.trans ds12122x25)
  · exact Bool.noConfusion (h.symm.trans ds12122x26)

end RainbowSix.Cert
