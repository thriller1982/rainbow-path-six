import RainbowSix.CertSound
import RainbowSix.CertPlans

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def n0 : State := ⟨[⟨12,8,4⟩,⟨12,14,3⟩,⟨12,13,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],4,7⟩
private def tn0 : Tree :=
  .node [.reject 107189,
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

theorem ds12041x0 : oppositePlan ⟨[⟨12,8,4⟩,⟨12,14,3⟩,⟨12,13,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],4,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn0

private def n1 : State := ⟨[⟨12,28,4⟩,⟨12,14,3⟩,⟨12,13,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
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

theorem ds12041x1 : oppositePlan ⟨[⟨12,28,4⟩,⟨12,14,3⟩,⟨12,13,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn1

private def n2 : State := ⟨[⟨12,14,4⟩,⟨12,8,3⟩,⟨12,13,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],4,7⟩
private def tn2 : Tree :=
  .node [.reject 107189,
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

theorem ds12041x2 : oppositePlan ⟨[⟨12,14,4⟩,⟨12,8,3⟩,⟨12,13,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],4,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn2

private def n3 : State := ⟨[⟨12,28,4⟩,⟨12,8,3⟩,⟨12,13,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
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

theorem ds12041x3 : oppositePlan ⟨[⟨12,28,4⟩,⟨12,8,3⟩,⟨12,13,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn3

private def n4 : State := ⟨[⟨12,14,4⟩,⟨12,28,3⟩,⟨12,13,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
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

theorem ds12041x4 : oppositePlan ⟨[⟨12,14,4⟩,⟨12,28,3⟩,⟨12,13,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn4

private def n5 : State := ⟨[⟨12,8,4⟩,⟨12,28,3⟩,⟨12,13,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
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
.reject 107189]
private theorem pn5 : finish [false,true,false,false] n5 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n5 2 4 3 4 [4] tn5 (by rfl)

theorem ds12041x5 : oppositePlan ⟨[⟨12,8,4⟩,⟨12,28,3⟩,⟨12,13,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn5

private def n6 : State := ⟨[⟨12,44,4⟩,⟨12,28,3⟩,⟨12,13,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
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
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn6 : finish [false,true,false,false] n6 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n6 2 4 3 4 [4] tn6 (by rfl)

theorem ds12041x6 : oppositePlan ⟨[⟨12,44,4⟩,⟨12,28,3⟩,⟨12,13,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn6

private def n7 : State := ⟨[⟨12,8,4⟩,⟨12,13,3⟩,⟨12,14,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],4,7⟩
private def tn7 : Tree :=
  .node [.reject 107189,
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

theorem ds12041x7 : oppositePlan ⟨[⟨12,8,4⟩,⟨12,13,3⟩,⟨12,14,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],4,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn7

private def n8 : State := ⟨[⟨12,28,4⟩,⟨12,13,3⟩,⟨12,14,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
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
.reject 107189]
private theorem pn8 : finish [false,true,false,false] n8 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n8 2 4 3 4 [4] tn8 (by rfl)

theorem ds12041x8 : oppositePlan ⟨[⟨12,28,4⟩,⟨12,13,3⟩,⟨12,14,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn8

private def n9 : State := ⟨[⟨12,13,4⟩,⟨12,8,3⟩,⟨12,14,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],4,7⟩
private def tn9 : Tree :=
  .node [.reject 107189,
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

theorem ds12041x9 : oppositePlan ⟨[⟨12,13,4⟩,⟨12,8,3⟩,⟨12,14,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],4,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn9

private def n10 : State := ⟨[⟨12,28,4⟩,⟨12,8,3⟩,⟨12,14,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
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
.reject 107189]
private theorem pn10 : finish [false,true,false,false] n10 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n10 2 4 3 4 [4] tn10 (by rfl)

theorem ds12041x10 : oppositePlan ⟨[⟨12,28,4⟩,⟨12,8,3⟩,⟨12,14,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn10

private def n11 : State := ⟨[⟨12,13,4⟩,⟨12,28,3⟩,⟨12,14,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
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

theorem ds12041x11 : oppositePlan ⟨[⟨12,13,4⟩,⟨12,28,3⟩,⟨12,14,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn11

private def n12 : State := ⟨[⟨12,8,4⟩,⟨12,28,3⟩,⟨12,14,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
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
.reject 107189]
private theorem pn12 : finish [false,true,false,false] n12 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n12 2 4 3 4 [4] tn12 (by rfl)

theorem ds12041x12 : oppositePlan ⟨[⟨12,8,4⟩,⟨12,28,3⟩,⟨12,14,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn12

private def n13 : State := ⟨[⟨12,44,4⟩,⟨12,28,3⟩,⟨12,14,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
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
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn13 : finish [false,true,false,false] n13 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n13 2 4 3 4 [4] tn13 (by rfl)

theorem ds12041x13 : oppositePlan ⟨[⟨12,44,4⟩,⟨12,28,3⟩,⟨12,14,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn13

private def n14 : State := ⟨[⟨12,14,4⟩,⟨12,13,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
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

theorem ds12041x14 : oppositePlan ⟨[⟨12,14,4⟩,⟨12,13,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn14

private def n15 : State := ⟨[⟨12,8,4⟩,⟨12,13,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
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
.reject 107189]
private theorem pn15 : finish [false,true,false,false] n15 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n15 2 4 3 4 [4] tn15 (by rfl)

theorem ds12041x15 : oppositePlan ⟨[⟨12,8,4⟩,⟨12,13,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn15

private def n16 : State := ⟨[⟨12,44,4⟩,⟨12,13,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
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
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn16 : finish [false,true,false,false] n16 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n16 2 4 3 4 [4] tn16 (by rfl)

theorem ds12041x16 : oppositePlan ⟨[⟨12,44,4⟩,⟨12,13,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn16

private def n17 : State := ⟨[⟨12,13,4⟩,⟨12,14,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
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

theorem ds12041x17 : oppositePlan ⟨[⟨12,13,4⟩,⟨12,14,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn17

private def n18 : State := ⟨[⟨12,8,4⟩,⟨12,14,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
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
.reject 107189]
private theorem pn18 : finish [false,true,false,false] n18 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n18 2 4 3 4 [4] tn18 (by rfl)

theorem ds12041x18 : oppositePlan ⟨[⟨12,8,4⟩,⟨12,14,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn18

private def n19 : State := ⟨[⟨12,44,4⟩,⟨12,14,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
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
.reject 107189]
private theorem pn19 : finish [false,true,false,false] n19 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n19 2 4 3 4 [4] tn19 (by rfl)

theorem ds12041x19 : oppositePlan ⟨[⟨12,44,4⟩,⟨12,14,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn19

private def n20 : State := ⟨[⟨12,13,4⟩,⟨12,8,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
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

theorem ds12041x20 : oppositePlan ⟨[⟨12,13,4⟩,⟨12,8,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn20

private def n21 : State := ⟨[⟨12,14,4⟩,⟨12,8,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩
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
.reject 107189]
private theorem pn21 : finish [false,true,false,false] n21 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n21 2 4 3 4 [4] tn21 (by rfl)

theorem ds12041x21 : oppositePlan ⟨[⟨12,14,4⟩,⟨12,8,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],5,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn21

private def n22 : State := ⟨[⟨12,44,4⟩,⟨12,8,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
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

theorem ds12041x22 : oppositePlan ⟨[⟨12,44,4⟩,⟨12,8,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn22

private def n23 : State := ⟨[⟨12,13,4⟩,⟨12,44,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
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

theorem ds12041x23 : oppositePlan ⟨[⟨12,13,4⟩,⟨12,44,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn23

private def n24 : State := ⟨[⟨12,14,4⟩,⟨12,44,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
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

theorem ds12041x24 : oppositePlan ⟨[⟨12,14,4⟩,⟨12,44,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn24

private def n25 : State := ⟨[⟨12,8,4⟩,⟨12,44,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩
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
.reject 107189]
private theorem pn25 : finish [false,true,false,false] n25 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n25 2 4 3 4 [4] tn25 (by rfl)

theorem ds12041x25 : oppositePlan ⟨[⟨12,8,4⟩,⟨12,44,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],6,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn25

private def n26 : State := ⟨[⟨12,76,4⟩,⟨12,44,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩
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
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189,
.reject 107189]
private theorem pn26 : finish [false,true,false,false] n26 2 4 3 4 [4] = false :=
  verify_sound [false,true,false,false] n26 2 4 3 4 [4] tn26 (by rfl)

theorem ds12041x26 : oppositePlan ⟨[⟨12,76,4⟩,⟨12,44,3⟩,⟨12,28,1⟩,⟨12,4,0⟩,⟨4,0,1⟩,⟨0,1,2⟩,⟨1,3,3⟩,⟨3,2,4⟩,⟨2,0,5⟩,⟨0,8,6⟩],7,7⟩ (sevenRoute 12 false) 4 (dPlan 12 false 4 1) = false := pn26

end RainbowSix.Cert
