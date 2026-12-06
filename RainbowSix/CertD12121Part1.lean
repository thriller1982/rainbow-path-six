import RainbowSix.CertSound
import RainbowSix.CertPlans

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def n0 : State := ⟨[⟨12,28,5⟩,⟨12,14,3⟩,⟨12,13,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩
private def tn0 : Tree :=
  .node [.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141]
private theorem pn0 : finish [true,false,false,false] n0 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n0 3 2 2 2 [2] tn0 (by rfl)

theorem ds12121x0 : oppositePlan ⟨[⟨12,28,5⟩,⟨12,14,3⟩,⟨12,13,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn0

private def n1 : State := ⟨[⟨12,14,5⟩,⟨12,8,3⟩,⟨12,13,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],4,7⟩
private def tn1 : Tree :=
  .node [.reject 836141,
.reject 1360821,
.reject 39469,
.reject 836141,
.reject 1360821,
.reject 39469,
.reject 836141,
.reject 1360821,
.reject 39469]
private theorem pn1 : finish [true,false,false,false] n1 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n1 3 2 2 2 [2] tn1 (by rfl)

theorem ds12121x1 : oppositePlan ⟨[⟨12,14,5⟩,⟨12,8,3⟩,⟨12,13,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],4,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn1

private def n2 : State := ⟨[⟨12,28,5⟩,⟨12,8,3⟩,⟨12,13,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩
private def tn2 : Tree :=
  .node [.reject 836141,
.reject 1360821,
.reject 39469,
.reject 836141,
.reject 1360821,
.reject 39469,
.reject 836141,
.reject 1360821,
.reject 39469,
.reject 836141,
.reject 1360821,
.reject 39469]
private theorem pn2 : finish [true,false,false,false] n2 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n2 3 2 2 2 [2] tn2 (by rfl)

theorem ds12121x2 : oppositePlan ⟨[⟨12,28,5⟩,⟨12,8,3⟩,⟨12,13,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn2

private def n3 : State := ⟨[⟨12,14,5⟩,⟨12,28,3⟩,⟨12,13,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩
private def tn3 : Tree :=
  .node [.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141]
private theorem pn3 : finish [true,false,false,false] n3 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n3 3 2 2 2 [2] tn3 (by rfl)

theorem ds12121x3 : oppositePlan ⟨[⟨12,14,5⟩,⟨12,28,3⟩,⟨12,13,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn3

private def n4 : State := ⟨[⟨12,44,5⟩,⟨12,28,3⟩,⟨12,13,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],6,7⟩
private def tn4 : Tree :=
  .node [.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141]
private theorem pn4 : finish [true,false,false,false] n4 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n4 3 2 2 2 [2] tn4 (by rfl)

theorem ds12121x4 : oppositePlan ⟨[⟨12,44,5⟩,⟨12,28,3⟩,⟨12,13,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],6,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn4

private def n5 : State := ⟨[⟨12,28,5⟩,⟨12,13,3⟩,⟨12,14,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩
private def tn5 : Tree :=
  .node [.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141]
private theorem pn5 : finish [true,false,false,false] n5 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n5 3 2 2 2 [2] tn5 (by rfl)

theorem ds12121x5 : oppositePlan ⟨[⟨12,28,5⟩,⟨12,13,3⟩,⟨12,14,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn5

private def n6 : State := ⟨[⟨12,13,5⟩,⟨12,8,3⟩,⟨12,14,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],4,7⟩
private def tn6 : Tree :=
  .node [.reject 836141,
.reject 1360821,
.reject 39469,
.reject 836141,
.reject 1360821,
.reject 39469,
.reject 836141,
.reject 1360821,
.reject 39469]
private theorem pn6 : finish [true,false,false,false] n6 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n6 3 2 2 2 [2] tn6 (by rfl)

theorem ds12121x6 : oppositePlan ⟨[⟨12,13,5⟩,⟨12,8,3⟩,⟨12,14,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],4,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn6

private def n7 : State := ⟨[⟨12,28,5⟩,⟨12,8,3⟩,⟨12,14,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩
private def tn7 : Tree :=
  .node [.reject 836141,
.reject 1360821,
.reject 39469,
.reject 836141,
.reject 1360821,
.reject 39469,
.reject 836141,
.reject 1360821,
.reject 39469,
.reject 836141,
.reject 1360821,
.reject 39469]
private theorem pn7 : finish [true,false,false,false] n7 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n7 3 2 2 2 [2] tn7 (by rfl)

theorem ds12121x7 : oppositePlan ⟨[⟨12,28,5⟩,⟨12,8,3⟩,⟨12,14,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn7

private def n8 : State := ⟨[⟨12,13,5⟩,⟨12,28,3⟩,⟨12,14,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩
private def tn8 : Tree :=
  .node [.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141]
private theorem pn8 : finish [true,false,false,false] n8 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n8 3 2 2 2 [2] tn8 (by rfl)

theorem ds12121x8 : oppositePlan ⟨[⟨12,13,5⟩,⟨12,28,3⟩,⟨12,14,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn8

private def n9 : State := ⟨[⟨12,44,5⟩,⟨12,28,3⟩,⟨12,14,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],6,7⟩
private def tn9 : Tree :=
  .node [.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141]
private theorem pn9 : finish [true,false,false,false] n9 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n9 3 2 2 2 [2] tn9 (by rfl)

theorem ds12121x9 : oppositePlan ⟨[⟨12,44,5⟩,⟨12,28,3⟩,⟨12,14,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],6,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn9

private def n10 : State := ⟨[⟨12,14,5⟩,⟨12,13,3⟩,⟨12,8,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],4,7⟩
private def tn10 : Tree :=
  .node [.reject 836141,
.reject 72629,
.reject 836141,
.reject 836141,
.reject 72629,
.reject 836141,
.reject 836141,
.reject 72629,
.reject 836141]
private theorem pn10 : finish [true,false,false,false] n10 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n10 3 2 2 2 [2] tn10 (by rfl)

theorem ds12121x10 : oppositePlan ⟨[⟨12,14,5⟩,⟨12,13,3⟩,⟨12,8,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],4,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn10

private def n11 : State := ⟨[⟨12,28,5⟩,⟨12,13,3⟩,⟨12,8,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩
private def tn11 : Tree :=
  .node [.reject 836141,
.reject 72629,
.reject 836141,
.reject 836141,
.reject 72629,
.reject 836141,
.reject 836141,
.reject 72629,
.reject 836141,
.reject 836141,
.reject 72629,
.reject 836141]
private theorem pn11 : finish [true,false,false,false] n11 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n11 3 2 2 2 [2] tn11 (by rfl)

theorem ds12121x11 : oppositePlan ⟨[⟨12,28,5⟩,⟨12,13,3⟩,⟨12,8,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn11

private def n12 : State := ⟨[⟨12,13,5⟩,⟨12,14,3⟩,⟨12,8,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],4,7⟩
private def tn12 : Tree :=
  .node [.reject 836141,
.reject 72629,
.reject 836141,
.reject 836141,
.reject 72629,
.reject 836141,
.reject 836141,
.reject 72629,
.reject 836141]
private theorem pn12 : finish [true,false,false,false] n12 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n12 3 2 2 2 [2] tn12 (by rfl)

theorem ds12121x12 : oppositePlan ⟨[⟨12,13,5⟩,⟨12,14,3⟩,⟨12,8,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],4,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn12

private def n13 : State := ⟨[⟨12,28,5⟩,⟨12,14,3⟩,⟨12,8,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩
private def tn13 : Tree :=
  .node [.reject 836141,
.reject 72629,
.reject 836141,
.reject 836141,
.reject 72629,
.reject 836141,
.reject 836141,
.reject 72629,
.reject 836141,
.reject 836141,
.reject 72629,
.reject 836141]
private theorem pn13 : finish [true,false,false,false] n13 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n13 3 2 2 2 [2] tn13 (by rfl)

theorem ds12121x13 : oppositePlan ⟨[⟨12,28,5⟩,⟨12,14,3⟩,⟨12,8,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn13

private def n14 : State := ⟨[⟨12,13,5⟩,⟨12,28,3⟩,⟨12,8,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩
private def tn14 : Tree :=
  .node [.reject 836141,
.reject 72629,
.reject 836141,
.reject 836141,
.reject 72629,
.reject 836141,
.reject 836141,
.reject 72629,
.reject 836141,
.reject 836141,
.reject 72629,
.reject 836141]
private theorem pn14 : finish [true,false,false,false] n14 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n14 3 2 2 2 [2] tn14 (by rfl)

theorem ds12121x14 : oppositePlan ⟨[⟨12,13,5⟩,⟨12,28,3⟩,⟨12,8,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn14

private def n15 : State := ⟨[⟨12,14,5⟩,⟨12,28,3⟩,⟨12,8,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩
private def tn15 : Tree :=
  .node [.reject 836141,
.reject 72629,
.reject 836141,
.reject 836141,
.reject 72629,
.reject 836141,
.reject 836141,
.reject 72629,
.reject 836141,
.reject 836141,
.reject 72629,
.reject 836141]
private theorem pn15 : finish [true,false,false,false] n15 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n15 3 2 2 2 [2] tn15 (by rfl)

theorem ds12121x15 : oppositePlan ⟨[⟨12,14,5⟩,⟨12,28,3⟩,⟨12,8,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn15

private def n16 : State := ⟨[⟨12,44,5⟩,⟨12,28,3⟩,⟨12,8,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],6,7⟩
private def tn16 : Tree :=
  .node [.reject 836141,
.reject 72629,
.reject 836141,
.reject 836141,
.reject 72629,
.reject 836141,
.reject 836141,
.reject 72629,
.reject 836141,
.reject 836141,
.reject 72629,
.reject 836141,
.reject 836141,
.reject 72629,
.reject 836141]
private theorem pn16 : finish [true,false,false,false] n16 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n16 3 2 2 2 [2] tn16 (by rfl)

theorem ds12121x16 : oppositePlan ⟨[⟨12,44,5⟩,⟨12,28,3⟩,⟨12,8,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],6,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn16

private def n17 : State := ⟨[⟨12,14,5⟩,⟨12,13,3⟩,⟨12,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩
private def tn17 : Tree :=
  .node [.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141]
private theorem pn17 : finish [true,false,false,false] n17 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n17 3 2 2 2 [2] tn17 (by rfl)

theorem ds12121x17 : oppositePlan ⟨[⟨12,14,5⟩,⟨12,13,3⟩,⟨12,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn17

private def n18 : State := ⟨[⟨12,44,5⟩,⟨12,13,3⟩,⟨12,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],6,7⟩
private def tn18 : Tree :=
  .node [.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141]
private theorem pn18 : finish [true,false,false,false] n18 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n18 3 2 2 2 [2] tn18 (by rfl)

theorem ds12121x18 : oppositePlan ⟨[⟨12,44,5⟩,⟨12,13,3⟩,⟨12,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],6,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn18

private def n19 : State := ⟨[⟨12,13,5⟩,⟨12,14,3⟩,⟨12,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩
private def tn19 : Tree :=
  .node [.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141]
private theorem pn19 : finish [true,false,false,false] n19 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n19 3 2 2 2 [2] tn19 (by rfl)

theorem ds12121x19 : oppositePlan ⟨[⟨12,13,5⟩,⟨12,14,3⟩,⟨12,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn19

private def n20 : State := ⟨[⟨12,44,5⟩,⟨12,14,3⟩,⟨12,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],6,7⟩
private def tn20 : Tree :=
  .node [.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141]
private theorem pn20 : finish [true,false,false,false] n20 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n20 3 2 2 2 [2] tn20 (by rfl)

theorem ds12121x20 : oppositePlan ⟨[⟨12,44,5⟩,⟨12,14,3⟩,⟨12,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],6,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn20

private def n21 : State := ⟨[⟨12,13,5⟩,⟨12,8,3⟩,⟨12,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩
private def tn21 : Tree :=
  .node [.reject 836141,
.reject 1360821,
.reject 39469,
.reject 836141,
.reject 1360821,
.reject 39469,
.reject 836141,
.reject 1360821,
.reject 39469,
.reject 836141,
.reject 1360821,
.reject 39469]
private theorem pn21 : finish [true,false,false,false] n21 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n21 3 2 2 2 [2] tn21 (by rfl)

theorem ds12121x21 : oppositePlan ⟨[⟨12,13,5⟩,⟨12,8,3⟩,⟨12,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn21

private def n22 : State := ⟨[⟨12,14,5⟩,⟨12,8,3⟩,⟨12,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩
private def tn22 : Tree :=
  .node [.reject 836141,
.reject 1360821,
.reject 39469,
.reject 836141,
.reject 1360821,
.reject 39469,
.reject 836141,
.reject 1360821,
.reject 39469,
.reject 836141,
.reject 1360821,
.reject 39469]
private theorem pn22 : finish [true,false,false,false] n22 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n22 3 2 2 2 [2] tn22 (by rfl)

theorem ds12121x22 : oppositePlan ⟨[⟨12,14,5⟩,⟨12,8,3⟩,⟨12,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],5,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn22

private def n23 : State := ⟨[⟨12,44,5⟩,⟨12,8,3⟩,⟨12,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],6,7⟩
private def tn23 : Tree :=
  .node [.reject 836141,
.reject 1360821,
.reject 39469,
.reject 836141,
.reject 1360821,
.reject 39469,
.reject 836141,
.reject 1360821,
.reject 39469,
.reject 836141,
.reject 1360821,
.reject 39469,
.reject 836141,
.reject 1360821,
.reject 39469]
private theorem pn23 : finish [true,false,false,false] n23 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n23 3 2 2 2 [2] tn23 (by rfl)

theorem ds12121x23 : oppositePlan ⟨[⟨12,44,5⟩,⟨12,8,3⟩,⟨12,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],6,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn23

private def n24 : State := ⟨[⟨12,13,5⟩,⟨12,44,3⟩,⟨12,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],6,7⟩
private def tn24 : Tree :=
  .node [.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141]
private theorem pn24 : finish [true,false,false,false] n24 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n24 3 2 2 2 [2] tn24 (by rfl)

theorem ds12121x24 : oppositePlan ⟨[⟨12,13,5⟩,⟨12,44,3⟩,⟨12,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],6,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn24

private def n25 : State := ⟨[⟨12,14,5⟩,⟨12,44,3⟩,⟨12,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],6,7⟩
private def tn25 : Tree :=
  .node [.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141]
private theorem pn25 : finish [true,false,false,false] n25 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n25 3 2 2 2 [2] tn25 (by rfl)

theorem ds12121x25 : oppositePlan ⟨[⟨12,14,5⟩,⟨12,44,3⟩,⟨12,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],6,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn25

private def n26 : State := ⟨[⟨12,76,5⟩,⟨12,44,3⟩,⟨12,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],7,7⟩
private def tn26 : Tree :=
  .node [.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141]
private theorem pn26 : finish [true,false,false,false] n26 3 2 2 2 [2] = false :=
  verify_sound [true,false,false,false] n26 3 2 2 2 [2] tn26 (by rfl)

theorem ds12121x26 : oppositePlan ⟨[⟨12,76,5⟩,⟨12,44,3⟩,⟨12,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,12,6⟩],7,7⟩ (sevenRoute 12 true) 2 (dPlan 12 true 2 1) = false := pn26

end RainbowSix.Cert
