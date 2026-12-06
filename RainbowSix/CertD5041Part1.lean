import RainbowSix.CertSound
import RainbowSix.CertPlans

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def n0 : State := ⟨[⟨5,1,4⟩,⟨5,13,3⟩,⟨5,7,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],4,7⟩
private def tn0 : Tree :=
  .node [.reject 4855861,
.reject 4331573,
.reject 4331573,
.reject 4855861,
.reject 4331573,
.reject 4331573,
.reject 4855861,
.reject 4331573,
.reject 4331573]
private theorem pn0 : finish [false,true,false,false] n0 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n0 2 4 3 4 [4] tn0 (by rfl)

theorem ds5041x0 : oppositePlan ⟨[⟨5,1,4⟩,⟨5,13,3⟩,⟨5,7,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],4,7⟩ (sevenRoute 5 false) 4 (dPlan 5 false 4 1) = false := pn0

private def n1 : State := ⟨[⟨5,21,4⟩,⟨5,13,3⟩,⟨5,7,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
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

theorem ds5041x1 : oppositePlan ⟨[⟨5,21,4⟩,⟨5,13,3⟩,⟨5,7,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 5 false) 4 (dPlan 5 false 4 1) = false := pn1

private def n2 : State := ⟨[⟨5,1,4⟩,⟨5,21,3⟩,⟨5,7,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn2 : Tree :=
  .node [.reject 4855861,
.reject 4331573,
.reject 4331573,
.reject 4855861,
.reject 4331573,
.reject 4331573,
.reject 4855861,
.reject 4331573,
.reject 4331573,
.reject 4855861,
.reject 4331573,
.reject 4331573]
private theorem pn2 : finish [false,true,false,false] n2 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n2 2 4 3 4 [4] tn2 (by rfl)

theorem ds5041x2 : oppositePlan ⟨[⟨5,1,4⟩,⟨5,21,3⟩,⟨5,7,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 5 false) 4 (dPlan 5 false 4 1) = false := pn2

private def n3 : State := ⟨[⟨5,13,4⟩,⟨5,21,3⟩,⟨5,7,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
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

theorem ds5041x3 : oppositePlan ⟨[⟨5,13,4⟩,⟨5,21,3⟩,⟨5,7,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 5 false) 4 (dPlan 5 false 4 1) = false := pn3

private def n4 : State := ⟨[⟨5,37,4⟩,⟨5,21,3⟩,⟨5,7,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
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
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn4 : finish [false,true,false,false] n4 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n4 2 4 3 4 [4] tn4 (by rfl)

theorem ds5041x4 : oppositePlan ⟨[⟨5,37,4⟩,⟨5,21,3⟩,⟨5,7,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 5 false) 4 (dPlan 5 false 4 1) = false := pn4

private def n5 : State := ⟨[⟨5,1,4⟩,⟨5,7,3⟩,⟨5,13,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],4,7⟩
private def tn5 : Tree :=
  .node [.reject 4855861,
.reject 4331573,
.reject 4331573,
.reject 4855861,
.reject 4331573,
.reject 4331573,
.reject 4855861,
.reject 4331573,
.reject 4331573]
private theorem pn5 : finish [false,true,false,false] n5 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n5 2 4 3 4 [4] tn5 (by rfl)

theorem ds5041x5 : oppositePlan ⟨[⟨5,1,4⟩,⟨5,7,3⟩,⟨5,13,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],4,7⟩ (sevenRoute 5 false) 4 (dPlan 5 false 4 1) = false := pn5

private def n6 : State := ⟨[⟨5,21,4⟩,⟨5,7,3⟩,⟨5,13,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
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

theorem ds5041x6 : oppositePlan ⟨[⟨5,21,4⟩,⟨5,7,3⟩,⟨5,13,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 5 false) 4 (dPlan 5 false 4 1) = false := pn6

private def n7 : State := ⟨[⟨5,7,4⟩,⟨5,21,3⟩,⟨5,13,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn7 : Tree :=
  .node [.reject 4855857,
.reject 4331569,
.reject 4331569,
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

theorem ds5041x7 : oppositePlan ⟨[⟨5,7,4⟩,⟨5,21,3⟩,⟨5,13,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 5 false) 4 (dPlan 5 false 4 1) = false := pn7

private def n8 : State := ⟨[⟨5,1,4⟩,⟨5,21,3⟩,⟨5,13,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn8 : Tree :=
  .node [.reject 4855861,
.reject 4331573,
.reject 4331573,
.reject 4855861,
.reject 4331573,
.reject 4331573,
.reject 4855861,
.reject 4331573,
.reject 4331573,
.reject 4855861,
.reject 4331573,
.reject 4331573]
private theorem pn8 : finish [false,true,false,false] n8 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n8 2 4 3 4 [4] tn8 (by rfl)

theorem ds5041x8 : oppositePlan ⟨[⟨5,1,4⟩,⟨5,21,3⟩,⟨5,13,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 5 false) 4 (dPlan 5 false 4 1) = false := pn8

private def n9 : State := ⟨[⟨5,37,4⟩,⟨5,21,3⟩,⟨5,13,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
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

theorem ds5041x9 : oppositePlan ⟨[⟨5,37,4⟩,⟨5,21,3⟩,⟨5,13,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 5 false) 4 (dPlan 5 false 4 1) = false := pn9

private def n10 : State := ⟨[⟨5,1,4⟩,⟨5,7,3⟩,⟨5,21,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn10 : Tree :=
  .node [.reject 4855861,
.reject 4331573,
.reject 4331573,
.reject 4855861,
.reject 4331573,
.reject 4331573,
.reject 4855861,
.reject 4331573,
.reject 4331573,
.reject 4855861,
.reject 4331573,
.reject 4331573]
private theorem pn10 : finish [false,true,false,false] n10 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n10 2 4 3 4 [4] tn10 (by rfl)

theorem ds5041x10 : oppositePlan ⟨[⟨5,1,4⟩,⟨5,7,3⟩,⟨5,21,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 5 false) 4 (dPlan 5 false 4 1) = false := pn10

private def n11 : State := ⟨[⟨5,13,4⟩,⟨5,7,3⟩,⟨5,21,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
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
.reject 107189]
private theorem pn11 : finish [false,true,false,false] n11 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n11 2 4 3 4 [4] tn11 (by rfl)

theorem ds5041x11 : oppositePlan ⟨[⟨5,13,4⟩,⟨5,7,3⟩,⟨5,21,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 5 false) 4 (dPlan 5 false 4 1) = false := pn11

private def n12 : State := ⟨[⟨5,37,4⟩,⟨5,7,3⟩,⟨5,21,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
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
.reject 107189]
private theorem pn12 : finish [false,true,false,false] n12 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n12 2 4 3 4 [4] tn12 (by rfl)

theorem ds5041x12 : oppositePlan ⟨[⟨5,37,4⟩,⟨5,7,3⟩,⟨5,21,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 5 false) 4 (dPlan 5 false 4 1) = false := pn12

private def n13 : State := ⟨[⟨5,7,4⟩,⟨5,13,3⟩,⟨5,21,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn13 : Tree :=
  .node [.reject 4855857,
.reject 4331569,
.reject 4331569,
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

theorem ds5041x13 : oppositePlan ⟨[⟨5,7,4⟩,⟨5,13,3⟩,⟨5,21,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 5 false) 4 (dPlan 5 false 4 1) = false := pn13

private def n14 : State := ⟨[⟨5,1,4⟩,⟨5,13,3⟩,⟨5,21,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
private def tn14 : Tree :=
  .node [.reject 4855861,
.reject 4331573,
.reject 4331573,
.reject 4855861,
.reject 4331573,
.reject 4331573,
.reject 4855861,
.reject 4331573,
.reject 4331573,
.reject 4855861,
.reject 4331573,
.reject 4331573]
private theorem pn14 : finish [false,true,false,false] n14 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n14 2 4 3 4 [4] tn14 (by rfl)

theorem ds5041x14 : oppositePlan ⟨[⟨5,1,4⟩,⟨5,13,3⟩,⟨5,21,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 5 false) 4 (dPlan 5 false 4 1) = false := pn14

private def n15 : State := ⟨[⟨5,37,4⟩,⟨5,13,3⟩,⟨5,21,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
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

theorem ds5041x15 : oppositePlan ⟨[⟨5,37,4⟩,⟨5,13,3⟩,⟨5,21,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 5 false) 4 (dPlan 5 false 4 1) = false := pn15

private def n16 : State := ⟨[⟨5,7,4⟩,⟨5,37,3⟩,⟨5,21,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn16 : Tree :=
  .node [.reject 4855857,
.reject 4331569,
.reject 4331569,
.reject 107189,
.reject 107189,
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

theorem ds5041x16 : oppositePlan ⟨[⟨5,7,4⟩,⟨5,37,3⟩,⟨5,21,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 5 false) 4 (dPlan 5 false 4 1) = false := pn16

private def n17 : State := ⟨[⟨5,1,4⟩,⟨5,37,3⟩,⟨5,21,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
private def tn17 : Tree :=
  .node [.reject 4855861,
.reject 4331573,
.reject 4331573,
.reject 4855861,
.reject 4331573,
.reject 4331573,
.reject 4855861,
.reject 4331573,
.reject 4331573,
.reject 4855861,
.reject 4331573,
.reject 4331573,
.reject 4855861,
.reject 4331573,
.reject 4331573]
private theorem pn17 : finish [false,true,false,false] n17 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n17 2 4 3 4 [4] tn17 (by rfl)

theorem ds5041x17 : oppositePlan ⟨[⟨5,1,4⟩,⟨5,37,3⟩,⟨5,21,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 5 false) 4 (dPlan 5 false 4 1) = false := pn17

private def n18 : State := ⟨[⟨5,13,4⟩,⟨5,37,3⟩,⟨5,21,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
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

theorem ds5041x18 : oppositePlan ⟨[⟨5,13,4⟩,⟨5,37,3⟩,⟨5,21,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 5 false) 4 (dPlan 5 false 4 1) = false := pn18

private def n19 : State := ⟨[⟨5,69,4⟩,⟨5,37,3⟩,⟨5,21,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩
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
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn19 : finish [false,true,false,false] n19 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n19 2 4 3 4 [4] tn19 (by rfl)

theorem ds5041x19 : oppositePlan ⟨[⟨5,69,4⟩,⟨5,37,3⟩,⟨5,21,1⟩,⟨5,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩ (sevenRoute 5 false) 4 (dPlan 5 false 4 1) = false := pn19

end RainbowSix.Cert
