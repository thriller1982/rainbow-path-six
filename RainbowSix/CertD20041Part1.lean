import RainbowSix.CertSound
import RainbowSix.CertPlans

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def n0 : State := ⟨[⟨20,16,4⟩,⟨20,22,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn0 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn0 : finish [false,true,false,false] n0 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n0 2 4 3 4 [4] tn0 (by rfl)

theorem ds20041x0 : oppositePlan ⟨[⟨20,16,4⟩,⟨20,22,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn0

private def n1 : State := ⟨[⟨20,28,4⟩,⟨20,22,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn1 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn1 : finish [false,true,false,false] n1 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n1 2 4 3 4 [4] tn1 (by rfl)

theorem ds20041x1 : oppositePlan ⟨[⟨20,28,4⟩,⟨20,22,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn1

private def n2 : State := ⟨[⟨20,52,4⟩,⟨20,22,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn2 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn2 : finish [false,true,false,false] n2 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n2 2 4 3 4 [4] tn2 (by rfl)

theorem ds20041x2 : oppositePlan ⟨[⟨20,52,4⟩,⟨20,22,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn2

private def n3 : State := ⟨[⟨20,22,4⟩,⟨20,16,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn3 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn3 : finish [false,true,false,false] n3 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n3 2 4 3 4 [4] tn3 (by rfl)

theorem ds20041x3 : oppositePlan ⟨[⟨20,22,4⟩,⟨20,16,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn3

private def n4 : State := ⟨[⟨20,28,4⟩,⟨20,16,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn4 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn4 : finish [false,true,false,false] n4 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n4 2 4 3 4 [4] tn4 (by rfl)

theorem ds20041x4 : oppositePlan ⟨[⟨20,28,4⟩,⟨20,16,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn4

private def n5 : State := ⟨[⟨20,52,4⟩,⟨20,16,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn5 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn5 : finish [false,true,false,false] n5 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n5 2 4 3 4 [4] tn5 (by rfl)

theorem ds20041x5 : oppositePlan ⟨[⟨20,52,4⟩,⟨20,16,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn5

private def n6 : State := ⟨[⟨20,22,4⟩,⟨20,28,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn6 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn6 : finish [false,true,false,false] n6 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n6 2 4 3 4 [4] tn6 (by rfl)

theorem ds20041x6 : oppositePlan ⟨[⟨20,22,4⟩,⟨20,28,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn6

private def n7 : State := ⟨[⟨20,16,4⟩,⟨20,28,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn7 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn7 : finish [false,true,false,false] n7 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n7 2 4 3 4 [4] tn7 (by rfl)

theorem ds20041x7 : oppositePlan ⟨[⟨20,16,4⟩,⟨20,28,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn7

private def n8 : State := ⟨[⟨20,52,4⟩,⟨20,28,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn8 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn8 : finish [false,true,false,false] n8 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n8 2 4 3 4 [4] tn8 (by rfl)

theorem ds20041x8 : oppositePlan ⟨[⟨20,52,4⟩,⟨20,28,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn8

private def n9 : State := ⟨[⟨20,22,4⟩,⟨20,52,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn9 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn9 : finish [false,true,false,false] n9 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n9 2 4 3 4 [4] tn9 (by rfl)

theorem ds20041x9 : oppositePlan ⟨[⟨20,22,4⟩,⟨20,52,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn9

private def n10 : State := ⟨[⟨20,16,4⟩,⟨20,52,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn10 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn10 : finish [false,true,false,false] n10 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n10 2 4 3 4 [4] tn10 (by rfl)

theorem ds20041x10 : oppositePlan ⟨[⟨20,16,4⟩,⟨20,52,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn10

private def n11 : State := ⟨[⟨20,28,4⟩,⟨20,52,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn11 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn11 : finish [false,true,false,false] n11 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n11 2 4 3 4 [4] tn11 (by rfl)

theorem ds20041x11 : oppositePlan ⟨[⟨20,28,4⟩,⟨20,52,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn11

private def n12 : State := ⟨[⟨20,84,4⟩,⟨20,52,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩
private def tn12 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn12 : finish [false,true,false,false] n12 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n12 2 4 3 4 [4] tn12 (by rfl)

theorem ds20041x12 : oppositePlan ⟨[⟨20,84,4⟩,⟨20,52,3⟩,⟨20,21,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn12

private def n13 : State := ⟨[⟨20,16,4⟩,⟨20,21,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn13 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn13 : finish [false,true,false,false] n13 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n13 2 4 3 4 [4] tn13 (by rfl)

theorem ds20041x13 : oppositePlan ⟨[⟨20,16,4⟩,⟨20,21,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn13

private def n14 : State := ⟨[⟨20,28,4⟩,⟨20,21,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn14 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn14 : finish [false,true,false,false] n14 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n14 2 4 3 4 [4] tn14 (by rfl)

theorem ds20041x14 : oppositePlan ⟨[⟨20,28,4⟩,⟨20,21,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn14

private def n15 : State := ⟨[⟨20,52,4⟩,⟨20,21,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn15 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn15 : finish [false,true,false,false] n15 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n15 2 4 3 4 [4] tn15 (by rfl)

theorem ds20041x15 : oppositePlan ⟨[⟨20,52,4⟩,⟨20,21,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn15

private def n16 : State := ⟨[⟨20,21,4⟩,⟨20,16,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn16 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn16 : finish [false,true,false,false] n16 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n16 2 4 3 4 [4] tn16 (by rfl)

theorem ds20041x16 : oppositePlan ⟨[⟨20,21,4⟩,⟨20,16,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn16

private def n17 : State := ⟨[⟨20,28,4⟩,⟨20,16,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn17 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn17 : finish [false,true,false,false] n17 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n17 2 4 3 4 [4] tn17 (by rfl)

theorem ds20041x17 : oppositePlan ⟨[⟨20,28,4⟩,⟨20,16,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn17

private def n18 : State := ⟨[⟨20,52,4⟩,⟨20,16,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn18 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn18 : finish [false,true,false,false] n18 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n18 2 4 3 4 [4] tn18 (by rfl)

theorem ds20041x18 : oppositePlan ⟨[⟨20,52,4⟩,⟨20,16,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn18

private def n19 : State := ⟨[⟨20,21,4⟩,⟨20,28,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn19 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn19 : finish [false,true,false,false] n19 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n19 2 4 3 4 [4] tn19 (by rfl)

theorem ds20041x19 : oppositePlan ⟨[⟨20,21,4⟩,⟨20,28,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn19

private def n20 : State := ⟨[⟨20,16,4⟩,⟨20,28,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn20 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn20 : finish [false,true,false,false] n20 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n20 2 4 3 4 [4] tn20 (by rfl)

theorem ds20041x20 : oppositePlan ⟨[⟨20,16,4⟩,⟨20,28,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn20

private def n21 : State := ⟨[⟨20,52,4⟩,⟨20,28,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn21 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn21 : finish [false,true,false,false] n21 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n21 2 4 3 4 [4] tn21 (by rfl)

theorem ds20041x21 : oppositePlan ⟨[⟨20,52,4⟩,⟨20,28,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn21

private def n22 : State := ⟨[⟨20,21,4⟩,⟨20,52,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn22 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn22 : finish [false,true,false,false] n22 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n22 2 4 3 4 [4] tn22 (by rfl)

theorem ds20041x22 : oppositePlan ⟨[⟨20,21,4⟩,⟨20,52,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn22

private def n23 : State := ⟨[⟨20,16,4⟩,⟨20,52,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn23 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn23 : finish [false,true,false,false] n23 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n23 2 4 3 4 [4] tn23 (by rfl)

theorem ds20041x23 : oppositePlan ⟨[⟨20,16,4⟩,⟨20,52,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn23

private def n24 : State := ⟨[⟨20,28,4⟩,⟨20,52,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn24 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn24 : finish [false,true,false,false] n24 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n24 2 4 3 4 [4] tn24 (by rfl)

theorem ds20041x24 : oppositePlan ⟨[⟨20,28,4⟩,⟨20,52,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn24

private def n25 : State := ⟨[⟨20,84,4⟩,⟨20,52,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩
private def tn25 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn25 : finish [false,true,false,false] n25 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n25 2 4 3 4 [4] tn25 (by rfl)

theorem ds20041x25 : oppositePlan ⟨[⟨20,84,4⟩,⟨20,52,3⟩,⟨20,22,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn25

private def n26 : State := ⟨[⟨20,22,4⟩,⟨20,21,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn26 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn26 : finish [false,true,false,false] n26 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n26 2 4 3 4 [4] tn26 (by rfl)

theorem ds20041x26 : oppositePlan ⟨[⟨20,22,4⟩,⟨20,21,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn26

private def n27 : State := ⟨[⟨20,28,4⟩,⟨20,21,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn27 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn27 : finish [false,true,false,false] n27 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n27 2 4 3 4 [4] tn27 (by rfl)

theorem ds20041x27 : oppositePlan ⟨[⟨20,28,4⟩,⟨20,21,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn27

private def n28 : State := ⟨[⟨20,52,4⟩,⟨20,21,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn28 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn28 : finish [false,true,false,false] n28 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n28 2 4 3 4 [4] tn28 (by rfl)

theorem ds20041x28 : oppositePlan ⟨[⟨20,52,4⟩,⟨20,21,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn28

private def n29 : State := ⟨[⟨20,21,4⟩,⟨20,22,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn29 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn29 : finish [false,true,false,false] n29 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n29 2 4 3 4 [4] tn29 (by rfl)

theorem ds20041x29 : oppositePlan ⟨[⟨20,21,4⟩,⟨20,22,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn29

private def n30 : State := ⟨[⟨20,28,4⟩,⟨20,22,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn30 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn30 : finish [false,true,false,false] n30 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n30 2 4 3 4 [4] tn30 (by rfl)

theorem ds20041x30 : oppositePlan ⟨[⟨20,28,4⟩,⟨20,22,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn30

private def n31 : State := ⟨[⟨20,52,4⟩,⟨20,22,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn31 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn31 : finish [false,true,false,false] n31 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n31 2 4 3 4 [4] tn31 (by rfl)

theorem ds20041x31 : oppositePlan ⟨[⟨20,52,4⟩,⟨20,22,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn31

private def n32 : State := ⟨[⟨20,21,4⟩,⟨20,28,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn32 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn32 : finish [false,true,false,false] n32 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n32 2 4 3 4 [4] tn32 (by rfl)

theorem ds20041x32 : oppositePlan ⟨[⟨20,21,4⟩,⟨20,28,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn32

private def n33 : State := ⟨[⟨20,22,4⟩,⟨20,28,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn33 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn33 : finish [false,true,false,false] n33 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n33 2 4 3 4 [4] tn33 (by rfl)

theorem ds20041x33 : oppositePlan ⟨[⟨20,22,4⟩,⟨20,28,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn33

private def n34 : State := ⟨[⟨20,52,4⟩,⟨20,28,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn34 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn34 : finish [false,true,false,false] n34 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n34 2 4 3 4 [4] tn34 (by rfl)

theorem ds20041x34 : oppositePlan ⟨[⟨20,52,4⟩,⟨20,28,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn34

private def n35 : State := ⟨[⟨20,21,4⟩,⟨20,52,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn35 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn35 : finish [false,true,false,false] n35 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n35 2 4 3 4 [4] tn35 (by rfl)

theorem ds20041x35 : oppositePlan ⟨[⟨20,21,4⟩,⟨20,52,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn35

private def n36 : State := ⟨[⟨20,22,4⟩,⟨20,52,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn36 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn36 : finish [false,true,false,false] n36 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n36 2 4 3 4 [4] tn36 (by rfl)

theorem ds20041x36 : oppositePlan ⟨[⟨20,22,4⟩,⟨20,52,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn36

private def n37 : State := ⟨[⟨20,28,4⟩,⟨20,52,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn37 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn37 : finish [false,true,false,false] n37 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n37 2 4 3 4 [4] tn37 (by rfl)

theorem ds20041x37 : oppositePlan ⟨[⟨20,28,4⟩,⟨20,52,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn37

private def n38 : State := ⟨[⟨20,84,4⟩,⟨20,52,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩
private def tn38 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn38 : finish [false,true,false,false] n38 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n38 2 4 3 4 [4] tn38 (by rfl)

theorem ds20041x38 : oppositePlan ⟨[⟨20,84,4⟩,⟨20,52,3⟩,⟨20,16,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn38

private def n39 : State := ⟨[⟨20,22,4⟩,⟨20,21,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn39 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn39 : finish [false,true,false,false] n39 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n39 2 4 3 4 [4] tn39 (by rfl)

theorem ds20041x39 : oppositePlan ⟨[⟨20,22,4⟩,⟨20,21,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn39

private def n40 : State := ⟨[⟨20,16,4⟩,⟨20,21,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn40 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn40 : finish [false,true,false,false] n40 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n40 2 4 3 4 [4] tn40 (by rfl)

theorem ds20041x40 : oppositePlan ⟨[⟨20,16,4⟩,⟨20,21,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn40

private def n41 : State := ⟨[⟨20,52,4⟩,⟨20,21,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn41 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn41 : finish [false,true,false,false] n41 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n41 2 4 3 4 [4] tn41 (by rfl)

theorem ds20041x41 : oppositePlan ⟨[⟨20,52,4⟩,⟨20,21,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn41

private def n42 : State := ⟨[⟨20,21,4⟩,⟨20,22,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn42 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn42 : finish [false,true,false,false] n42 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n42 2 4 3 4 [4] tn42 (by rfl)

theorem ds20041x42 : oppositePlan ⟨[⟨20,21,4⟩,⟨20,22,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn42

private def n43 : State := ⟨[⟨20,16,4⟩,⟨20,22,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn43 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn43 : finish [false,true,false,false] n43 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n43 2 4 3 4 [4] tn43 (by rfl)

theorem ds20041x43 : oppositePlan ⟨[⟨20,16,4⟩,⟨20,22,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn43

private def n44 : State := ⟨[⟨20,52,4⟩,⟨20,22,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn44 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn44 : finish [false,true,false,false] n44 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n44 2 4 3 4 [4] tn44 (by rfl)

theorem ds20041x44 : oppositePlan ⟨[⟨20,52,4⟩,⟨20,22,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn44

private def n45 : State := ⟨[⟨20,21,4⟩,⟨20,16,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn45 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn45 : finish [false,true,false,false] n45 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n45 2 4 3 4 [4] tn45 (by rfl)

theorem ds20041x45 : oppositePlan ⟨[⟨20,21,4⟩,⟨20,16,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn45

private def n46 : State := ⟨[⟨20,22,4⟩,⟨20,16,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn46 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn46 : finish [false,true,false,false] n46 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n46 2 4 3 4 [4] tn46 (by rfl)

theorem ds20041x46 : oppositePlan ⟨[⟨20,22,4⟩,⟨20,16,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn46

private def n47 : State := ⟨[⟨20,52,4⟩,⟨20,16,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn47 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn47 : finish [false,true,false,false] n47 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n47 2 4 3 4 [4] tn47 (by rfl)

theorem ds20041x47 : oppositePlan ⟨[⟨20,52,4⟩,⟨20,16,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn47

private def n48 : State := ⟨[⟨20,21,4⟩,⟨20,52,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn48 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn48 : finish [false,true,false,false] n48 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n48 2 4 3 4 [4] tn48 (by rfl)

theorem ds20041x48 : oppositePlan ⟨[⟨20,21,4⟩,⟨20,52,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn48

private def n49 : State := ⟨[⟨20,22,4⟩,⟨20,52,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn49 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn49 : finish [false,true,false,false] n49 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n49 2 4 3 4 [4] tn49 (by rfl)

theorem ds20041x49 : oppositePlan ⟨[⟨20,22,4⟩,⟨20,52,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn49

private def n50 : State := ⟨[⟨20,16,4⟩,⟨20,52,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn50 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn50 : finish [false,true,false,false] n50 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n50 2 4 3 4 [4] tn50 (by rfl)

theorem ds20041x50 : oppositePlan ⟨[⟨20,16,4⟩,⟨20,52,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn50

private def n51 : State := ⟨[⟨20,84,4⟩,⟨20,52,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩
private def tn51 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn51 : finish [false,true,false,false] n51 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n51 2 4 3 4 [4] tn51 (by rfl)

theorem ds20041x51 : oppositePlan ⟨[⟨20,84,4⟩,⟨20,52,3⟩,⟨20,28,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn51

private def n52 : State := ⟨[⟨20,22,4⟩,⟨20,21,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn52 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn52 : finish [false,true,false,false] n52 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n52 2 4 3 4 [4] tn52 (by rfl)

theorem ds20041x52 : oppositePlan ⟨[⟨20,22,4⟩,⟨20,21,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn52

private def n53 : State := ⟨[⟨20,16,4⟩,⟨20,21,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn53 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn53 : finish [false,true,false,false] n53 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n53 2 4 3 4 [4] tn53 (by rfl)

theorem ds20041x53 : oppositePlan ⟨[⟨20,16,4⟩,⟨20,21,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn53

private def n54 : State := ⟨[⟨20,28,4⟩,⟨20,21,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn54 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn54 : finish [false,true,false,false] n54 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n54 2 4 3 4 [4] tn54 (by rfl)

theorem ds20041x54 : oppositePlan ⟨[⟨20,28,4⟩,⟨20,21,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn54

private def n55 : State := ⟨[⟨20,84,4⟩,⟨20,21,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩
private def tn55 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn55 : finish [false,true,false,false] n55 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n55 2 4 3 4 [4] tn55 (by rfl)

theorem ds20041x55 : oppositePlan ⟨[⟨20,84,4⟩,⟨20,21,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn55

private def n56 : State := ⟨[⟨20,21,4⟩,⟨20,22,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn56 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn56 : finish [false,true,false,false] n56 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n56 2 4 3 4 [4] tn56 (by rfl)

theorem ds20041x56 : oppositePlan ⟨[⟨20,21,4⟩,⟨20,22,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn56

private def n57 : State := ⟨[⟨20,16,4⟩,⟨20,22,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn57 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn57 : finish [false,true,false,false] n57 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n57 2 4 3 4 [4] tn57 (by rfl)

theorem ds20041x57 : oppositePlan ⟨[⟨20,16,4⟩,⟨20,22,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn57

private def n58 : State := ⟨[⟨20,28,4⟩,⟨20,22,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn58 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn58 : finish [false,true,false,false] n58 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n58 2 4 3 4 [4] tn58 (by rfl)

theorem ds20041x58 : oppositePlan ⟨[⟨20,28,4⟩,⟨20,22,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn58

private def n59 : State := ⟨[⟨20,84,4⟩,⟨20,22,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩
private def tn59 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn59 : finish [false,true,false,false] n59 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n59 2 4 3 4 [4] tn59 (by rfl)

theorem ds20041x59 : oppositePlan ⟨[⟨20,84,4⟩,⟨20,22,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn59

private def n60 : State := ⟨[⟨20,21,4⟩,⟨20,16,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn60 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn60 : finish [false,true,false,false] n60 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n60 2 4 3 4 [4] tn60 (by rfl)

theorem ds20041x60 : oppositePlan ⟨[⟨20,21,4⟩,⟨20,16,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn60

private def n61 : State := ⟨[⟨20,22,4⟩,⟨20,16,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn61 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn61 : finish [false,true,false,false] n61 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n61 2 4 3 4 [4] tn61 (by rfl)

theorem ds20041x61 : oppositePlan ⟨[⟨20,22,4⟩,⟨20,16,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn61

private def n62 : State := ⟨[⟨20,28,4⟩,⟨20,16,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn62 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn62 : finish [false,true,false,false] n62 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n62 2 4 3 4 [4] tn62 (by rfl)

theorem ds20041x62 : oppositePlan ⟨[⟨20,28,4⟩,⟨20,16,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn62

private def n63 : State := ⟨[⟨20,84,4⟩,⟨20,16,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩
private def tn63 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn63 : finish [false,true,false,false] n63 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n63 2 4 3 4 [4] tn63 (by rfl)

theorem ds20041x63 : oppositePlan ⟨[⟨20,84,4⟩,⟨20,16,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn63

private def n64 : State := ⟨[⟨20,21,4⟩,⟨20,28,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn64 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn64 : finish [false,true,false,false] n64 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n64 2 4 3 4 [4] tn64 (by rfl)

theorem ds20041x64 : oppositePlan ⟨[⟨20,21,4⟩,⟨20,28,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn64

private def n65 : State := ⟨[⟨20,22,4⟩,⟨20,28,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn65 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn65 : finish [false,true,false,false] n65 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n65 2 4 3 4 [4] tn65 (by rfl)

theorem ds20041x65 : oppositePlan ⟨[⟨20,22,4⟩,⟨20,28,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn65

private def n66 : State := ⟨[⟨20,16,4⟩,⟨20,28,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn66 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn66 : finish [false,true,false,false] n66 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n66 2 4 3 4 [4] tn66 (by rfl)

theorem ds20041x66 : oppositePlan ⟨[⟨20,16,4⟩,⟨20,28,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn66

private def n67 : State := ⟨[⟨20,84,4⟩,⟨20,28,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩
private def tn67 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn67 : finish [false,true,false,false] n67 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n67 2 4 3 4 [4] tn67 (by rfl)

theorem ds20041x67 : oppositePlan ⟨[⟨20,84,4⟩,⟨20,28,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn67

private def n68 : State := ⟨[⟨20,21,4⟩,⟨20,84,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩
private def tn68 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn68 : finish [false,true,false,false] n68 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n68 2 4 3 4 [4] tn68 (by rfl)

theorem ds20041x68 : oppositePlan ⟨[⟨20,21,4⟩,⟨20,84,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn68

private def n69 : State := ⟨[⟨20,22,4⟩,⟨20,84,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩
private def tn69 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn69 : finish [false,true,false,false] n69 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n69 2 4 3 4 [4] tn69 (by rfl)

theorem ds20041x69 : oppositePlan ⟨[⟨20,22,4⟩,⟨20,84,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn69

private def n70 : State := ⟨[⟨20,16,4⟩,⟨20,84,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩
private def tn70 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn70 : finish [false,true,false,false] n70 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n70 2 4 3 4 [4] tn70 (by rfl)

theorem ds20041x70 : oppositePlan ⟨[⟨20,16,4⟩,⟨20,84,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn70

private def n71 : State := ⟨[⟨20,28,4⟩,⟨20,84,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩
private def tn71 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn71 : finish [false,true,false,false] n71 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n71 2 4 3 4 [4] tn71 (by rfl)

theorem ds20041x71 : oppositePlan ⟨[⟨20,28,4⟩,⟨20,84,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn71

private def n72 : State := ⟨[⟨20,148,4⟩,⟨20,84,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],8,7⟩
private def tn72 : Tree :=
  .node [.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn72 : finish [false,true,false,false] n72 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n72 2 4 3 4 [4] tn72 (by rfl)

theorem ds20041x72 : oppositePlan ⟨[⟨20,148,4⟩,⟨20,84,3⟩,⟨20,52,1⟩,⟨20,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],8,7⟩ (sevenRoute 20 false) 4 (dPlan 20 false 4 1) = false := pn72

end RainbowSix.Cert
