import RainbowSix.CertSound
import RainbowSix.CertPlans

namespace RainbowSix.Cert
open RainbowSix.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def n0 : State := ⟨[⟨20,16,5⟩,⟨20,22,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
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
private theorem pn0 : finish [true,true,true,false] n0 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n0 3 2 2 2 [2] tn0 (by rfl)

theorem ds20123x0 : oppositePlan ⟨[⟨20,16,5⟩,⟨20,22,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn0

private def n1 : State := ⟨[⟨20,28,5⟩,⟨20,22,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
private def tn1 : Tree :=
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
private theorem pn1 : finish [true,true,true,false] n1 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n1 3 2 2 2 [2] tn1 (by rfl)

theorem ds20123x1 : oppositePlan ⟨[⟨20,28,5⟩,⟨20,22,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn1

private def n2 : State := ⟨[⟨20,52,5⟩,⟨20,22,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn2 : Tree :=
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
private theorem pn2 : finish [true,true,true,false] n2 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n2 3 2 2 2 [2] tn2 (by rfl)

theorem ds20123x2 : oppositePlan ⟨[⟨20,52,5⟩,⟨20,22,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn2

private def n3 : State := ⟨[⟨20,22,5⟩,⟨20,16,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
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
private theorem pn3 : finish [true,true,true,false] n3 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n3 3 2 2 2 [2] tn3 (by rfl)

theorem ds20123x3 : oppositePlan ⟨[⟨20,22,5⟩,⟨20,16,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn3

private def n4 : State := ⟨[⟨20,28,5⟩,⟨20,16,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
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
.reject 836141]
private theorem pn4 : finish [true,true,true,false] n4 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n4 3 2 2 2 [2] tn4 (by rfl)

theorem ds20123x4 : oppositePlan ⟨[⟨20,28,5⟩,⟨20,16,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn4

private def n5 : State := ⟨[⟨20,52,5⟩,⟨20,16,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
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
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141]
private theorem pn5 : finish [true,true,true,false] n5 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n5 3 2 2 2 [2] tn5 (by rfl)

theorem ds20123x5 : oppositePlan ⟨[⟨20,52,5⟩,⟨20,16,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn5

private def n6 : State := ⟨[⟨20,22,5⟩,⟨20,28,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
private def tn6 : Tree :=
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
private theorem pn6 : finish [true,true,true,false] n6 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n6 3 2 2 2 [2] tn6 (by rfl)

theorem ds20123x6 : oppositePlan ⟨[⟨20,22,5⟩,⟨20,28,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn6

private def n7 : State := ⟨[⟨20,16,5⟩,⟨20,28,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
private def tn7 : Tree :=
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
private theorem pn7 : finish [true,true,true,false] n7 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n7 3 2 2 2 [2] tn7 (by rfl)

theorem ds20123x7 : oppositePlan ⟨[⟨20,16,5⟩,⟨20,28,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn7

private def n8 : State := ⟨[⟨20,52,5⟩,⟨20,28,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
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
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141]
private theorem pn8 : finish [true,true,true,false] n8 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n8 3 2 2 2 [2] tn8 (by rfl)

theorem ds20123x8 : oppositePlan ⟨[⟨20,52,5⟩,⟨20,28,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn8

private def n9 : State := ⟨[⟨20,22,5⟩,⟨20,52,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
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
private theorem pn9 : finish [true,true,true,false] n9 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n9 3 2 2 2 [2] tn9 (by rfl)

theorem ds20123x9 : oppositePlan ⟨[⟨20,22,5⟩,⟨20,52,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn9

private def n10 : State := ⟨[⟨20,16,5⟩,⟨20,52,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn10 : Tree :=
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
private theorem pn10 : finish [true,true,true,false] n10 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n10 3 2 2 2 [2] tn10 (by rfl)

theorem ds20123x10 : oppositePlan ⟨[⟨20,16,5⟩,⟨20,52,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn10

private def n11 : State := ⟨[⟨20,28,5⟩,⟨20,52,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn11 : Tree :=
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
private theorem pn11 : finish [true,true,true,false] n11 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n11 3 2 2 2 [2] tn11 (by rfl)

theorem ds20123x11 : oppositePlan ⟨[⟨20,28,5⟩,⟨20,52,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn11

private def n12 : State := ⟨[⟨20,84,5⟩,⟨20,52,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩
private def tn12 : Tree :=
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
private theorem pn12 : finish [true,true,true,false] n12 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n12 3 2 2 2 [2] tn12 (by rfl)

theorem ds20123x12 : oppositePlan ⟨[⟨20,84,5⟩,⟨20,52,3⟩,⟨20,21,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn12

private def n13 : State := ⟨[⟨20,16,5⟩,⟨20,21,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
private def tn13 : Tree :=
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
private theorem pn13 : finish [true,true,true,false] n13 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n13 3 2 2 2 [2] tn13 (by rfl)

theorem ds20123x13 : oppositePlan ⟨[⟨20,16,5⟩,⟨20,21,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn13

private def n14 : State := ⟨[⟨20,28,5⟩,⟨20,21,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
private def tn14 : Tree :=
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
private theorem pn14 : finish [true,true,true,false] n14 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n14 3 2 2 2 [2] tn14 (by rfl)

theorem ds20123x14 : oppositePlan ⟨[⟨20,28,5⟩,⟨20,21,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn14

private def n15 : State := ⟨[⟨20,52,5⟩,⟨20,21,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn15 : Tree :=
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
private theorem pn15 : finish [true,true,true,false] n15 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n15 3 2 2 2 [2] tn15 (by rfl)

theorem ds20123x15 : oppositePlan ⟨[⟨20,52,5⟩,⟨20,21,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn15

private def n16 : State := ⟨[⟨20,21,5⟩,⟨20,16,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
private def tn16 : Tree :=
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
private theorem pn16 : finish [true,true,true,false] n16 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n16 3 2 2 2 [2] tn16 (by rfl)

theorem ds20123x16 : oppositePlan ⟨[⟨20,21,5⟩,⟨20,16,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn16

private def n17 : State := ⟨[⟨20,28,5⟩,⟨20,16,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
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
private theorem pn17 : finish [true,true,true,false] n17 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n17 3 2 2 2 [2] tn17 (by rfl)

theorem ds20123x17 : oppositePlan ⟨[⟨20,28,5⟩,⟨20,16,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn17

private def n18 : State := ⟨[⟨20,52,5⟩,⟨20,16,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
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
private theorem pn18 : finish [true,true,true,false] n18 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n18 3 2 2 2 [2] tn18 (by rfl)

theorem ds20123x18 : oppositePlan ⟨[⟨20,52,5⟩,⟨20,16,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn18

private def n19 : State := ⟨[⟨20,21,5⟩,⟨20,28,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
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
private theorem pn19 : finish [true,true,true,false] n19 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n19 3 2 2 2 [2] tn19 (by rfl)

theorem ds20123x19 : oppositePlan ⟨[⟨20,21,5⟩,⟨20,28,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn19

private def n20 : State := ⟨[⟨20,16,5⟩,⟨20,28,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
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
.reject 836141]
private theorem pn20 : finish [true,true,true,false] n20 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n20 3 2 2 2 [2] tn20 (by rfl)

theorem ds20123x20 : oppositePlan ⟨[⟨20,16,5⟩,⟨20,28,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn20

private def n21 : State := ⟨[⟨20,52,5⟩,⟨20,28,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn21 : Tree :=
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
private theorem pn21 : finish [true,true,true,false] n21 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n21 3 2 2 2 [2] tn21 (by rfl)

theorem ds20123x21 : oppositePlan ⟨[⟨20,52,5⟩,⟨20,28,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn21

private def n22 : State := ⟨[⟨20,21,5⟩,⟨20,52,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn22 : Tree :=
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
private theorem pn22 : finish [true,true,true,false] n22 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n22 3 2 2 2 [2] tn22 (by rfl)

theorem ds20123x22 : oppositePlan ⟨[⟨20,21,5⟩,⟨20,52,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn22

private def n23 : State := ⟨[⟨20,16,5⟩,⟨20,52,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn23 : Tree :=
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
private theorem pn23 : finish [true,true,true,false] n23 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n23 3 2 2 2 [2] tn23 (by rfl)

theorem ds20123x23 : oppositePlan ⟨[⟨20,16,5⟩,⟨20,52,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn23

private def n24 : State := ⟨[⟨20,28,5⟩,⟨20,52,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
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
private theorem pn24 : finish [true,true,true,false] n24 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n24 3 2 2 2 [2] tn24 (by rfl)

theorem ds20123x24 : oppositePlan ⟨[⟨20,28,5⟩,⟨20,52,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn24

private def n25 : State := ⟨[⟨20,84,5⟩,⟨20,52,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩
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
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141]
private theorem pn25 : finish [true,true,true,false] n25 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n25 3 2 2 2 [2] tn25 (by rfl)

theorem ds20123x25 : oppositePlan ⟨[⟨20,84,5⟩,⟨20,52,3⟩,⟨20,22,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn25

private def n26 : State := ⟨[⟨20,22,5⟩,⟨20,21,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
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
.reject 836141]
private theorem pn26 : finish [true,true,true,false] n26 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n26 3 2 2 2 [2] tn26 (by rfl)

theorem ds20123x26 : oppositePlan ⟨[⟨20,22,5⟩,⟨20,21,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn26

private def n27 : State := ⟨[⟨20,28,5⟩,⟨20,21,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
private def tn27 : Tree :=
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
private theorem pn27 : finish [true,true,true,false] n27 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n27 3 2 2 2 [2] tn27 (by rfl)

theorem ds20123x27 : oppositePlan ⟨[⟨20,28,5⟩,⟨20,21,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn27

private def n28 : State := ⟨[⟨20,52,5⟩,⟨20,21,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn28 : Tree :=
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
private theorem pn28 : finish [true,true,true,false] n28 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n28 3 2 2 2 [2] tn28 (by rfl)

theorem ds20123x28 : oppositePlan ⟨[⟨20,52,5⟩,⟨20,21,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn28

private def n29 : State := ⟨[⟨20,21,5⟩,⟨20,22,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
private def tn29 : Tree :=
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
private theorem pn29 : finish [true,true,true,false] n29 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n29 3 2 2 2 [2] tn29 (by rfl)

theorem ds20123x29 : oppositePlan ⟨[⟨20,21,5⟩,⟨20,22,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn29

private def n30 : State := ⟨[⟨20,28,5⟩,⟨20,22,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
private def tn30 : Tree :=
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
private theorem pn30 : finish [true,true,true,false] n30 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n30 3 2 2 2 [2] tn30 (by rfl)

theorem ds20123x30 : oppositePlan ⟨[⟨20,28,5⟩,⟨20,22,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn30

private def n31 : State := ⟨[⟨20,52,5⟩,⟨20,22,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn31 : Tree :=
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
private theorem pn31 : finish [true,true,true,false] n31 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n31 3 2 2 2 [2] tn31 (by rfl)

theorem ds20123x31 : oppositePlan ⟨[⟨20,52,5⟩,⟨20,22,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn31

private def n32 : State := ⟨[⟨20,21,5⟩,⟨20,28,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
private def tn32 : Tree :=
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
private theorem pn32 : finish [true,true,true,false] n32 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n32 3 2 2 2 [2] tn32 (by rfl)

theorem ds20123x32 : oppositePlan ⟨[⟨20,21,5⟩,⟨20,28,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn32

private def n33 : State := ⟨[⟨20,22,5⟩,⟨20,28,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
private def tn33 : Tree :=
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
private theorem pn33 : finish [true,true,true,false] n33 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n33 3 2 2 2 [2] tn33 (by rfl)

theorem ds20123x33 : oppositePlan ⟨[⟨20,22,5⟩,⟨20,28,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn33

private def n34 : State := ⟨[⟨20,52,5⟩,⟨20,28,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn34 : Tree :=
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
private theorem pn34 : finish [true,true,true,false] n34 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n34 3 2 2 2 [2] tn34 (by rfl)

theorem ds20123x34 : oppositePlan ⟨[⟨20,52,5⟩,⟨20,28,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn34

private def n35 : State := ⟨[⟨20,21,5⟩,⟨20,52,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn35 : Tree :=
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
private theorem pn35 : finish [true,true,true,false] n35 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n35 3 2 2 2 [2] tn35 (by rfl)

theorem ds20123x35 : oppositePlan ⟨[⟨20,21,5⟩,⟨20,52,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn35

private def n36 : State := ⟨[⟨20,22,5⟩,⟨20,52,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn36 : Tree :=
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
private theorem pn36 : finish [true,true,true,false] n36 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n36 3 2 2 2 [2] tn36 (by rfl)

theorem ds20123x36 : oppositePlan ⟨[⟨20,22,5⟩,⟨20,52,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn36

private def n37 : State := ⟨[⟨20,28,5⟩,⟨20,52,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn37 : Tree :=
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
private theorem pn37 : finish [true,true,true,false] n37 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n37 3 2 2 2 [2] tn37 (by rfl)

theorem ds20123x37 : oppositePlan ⟨[⟨20,28,5⟩,⟨20,52,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn37

private def n38 : State := ⟨[⟨20,84,5⟩,⟨20,52,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩
private def tn38 : Tree :=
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
private theorem pn38 : finish [true,true,true,false] n38 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n38 3 2 2 2 [2] tn38 (by rfl)

theorem ds20123x38 : oppositePlan ⟨[⟨20,84,5⟩,⟨20,52,3⟩,⟨20,16,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn38

private def n39 : State := ⟨[⟨20,22,5⟩,⟨20,21,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
private def tn39 : Tree :=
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
private theorem pn39 : finish [true,true,true,false] n39 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n39 3 2 2 2 [2] tn39 (by rfl)

theorem ds20123x39 : oppositePlan ⟨[⟨20,22,5⟩,⟨20,21,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn39

private def n40 : State := ⟨[⟨20,16,5⟩,⟨20,21,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
private def tn40 : Tree :=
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
private theorem pn40 : finish [true,true,true,false] n40 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n40 3 2 2 2 [2] tn40 (by rfl)

theorem ds20123x40 : oppositePlan ⟨[⟨20,16,5⟩,⟨20,21,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn40

private def n41 : State := ⟨[⟨20,52,5⟩,⟨20,21,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn41 : Tree :=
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
private theorem pn41 : finish [true,true,true,false] n41 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n41 3 2 2 2 [2] tn41 (by rfl)

theorem ds20123x41 : oppositePlan ⟨[⟨20,52,5⟩,⟨20,21,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn41

private def n42 : State := ⟨[⟨20,21,5⟩,⟨20,22,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
private def tn42 : Tree :=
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
private theorem pn42 : finish [true,true,true,false] n42 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n42 3 2 2 2 [2] tn42 (by rfl)

theorem ds20123x42 : oppositePlan ⟨[⟨20,21,5⟩,⟨20,22,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn42

private def n43 : State := ⟨[⟨20,16,5⟩,⟨20,22,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
private def tn43 : Tree :=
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
private theorem pn43 : finish [true,true,true,false] n43 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n43 3 2 2 2 [2] tn43 (by rfl)

theorem ds20123x43 : oppositePlan ⟨[⟨20,16,5⟩,⟨20,22,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn43

private def n44 : State := ⟨[⟨20,52,5⟩,⟨20,22,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn44 : Tree :=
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
private theorem pn44 : finish [true,true,true,false] n44 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n44 3 2 2 2 [2] tn44 (by rfl)

theorem ds20123x44 : oppositePlan ⟨[⟨20,52,5⟩,⟨20,22,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn44

private def n45 : State := ⟨[⟨20,21,5⟩,⟨20,16,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
private def tn45 : Tree :=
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
private theorem pn45 : finish [true,true,true,false] n45 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n45 3 2 2 2 [2] tn45 (by rfl)

theorem ds20123x45 : oppositePlan ⟨[⟨20,21,5⟩,⟨20,16,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn45

private def n46 : State := ⟨[⟨20,22,5⟩,⟨20,16,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩
private def tn46 : Tree :=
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
private theorem pn46 : finish [true,true,true,false] n46 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n46 3 2 2 2 [2] tn46 (by rfl)

theorem ds20123x46 : oppositePlan ⟨[⟨20,22,5⟩,⟨20,16,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],5,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn46

private def n47 : State := ⟨[⟨20,52,5⟩,⟨20,16,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn47 : Tree :=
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
private theorem pn47 : finish [true,true,true,false] n47 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n47 3 2 2 2 [2] tn47 (by rfl)

theorem ds20123x47 : oppositePlan ⟨[⟨20,52,5⟩,⟨20,16,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn47

private def n48 : State := ⟨[⟨20,21,5⟩,⟨20,52,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn48 : Tree :=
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
private theorem pn48 : finish [true,true,true,false] n48 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n48 3 2 2 2 [2] tn48 (by rfl)

theorem ds20123x48 : oppositePlan ⟨[⟨20,21,5⟩,⟨20,52,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn48

private def n49 : State := ⟨[⟨20,22,5⟩,⟨20,52,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn49 : Tree :=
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
private theorem pn49 : finish [true,true,true,false] n49 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n49 3 2 2 2 [2] tn49 (by rfl)

theorem ds20123x49 : oppositePlan ⟨[⟨20,22,5⟩,⟨20,52,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn49

private def n50 : State := ⟨[⟨20,16,5⟩,⟨20,52,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn50 : Tree :=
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
private theorem pn50 : finish [true,true,true,false] n50 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n50 3 2 2 2 [2] tn50 (by rfl)

theorem ds20123x50 : oppositePlan ⟨[⟨20,16,5⟩,⟨20,52,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn50

private def n51 : State := ⟨[⟨20,84,5⟩,⟨20,52,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩
private def tn51 : Tree :=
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
private theorem pn51 : finish [true,true,true,false] n51 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n51 3 2 2 2 [2] tn51 (by rfl)

theorem ds20123x51 : oppositePlan ⟨[⟨20,84,5⟩,⟨20,52,3⟩,⟨20,28,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn51

private def n52 : State := ⟨[⟨20,22,5⟩,⟨20,21,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn52 : Tree :=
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
private theorem pn52 : finish [true,true,true,false] n52 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n52 3 2 2 2 [2] tn52 (by rfl)

theorem ds20123x52 : oppositePlan ⟨[⟨20,22,5⟩,⟨20,21,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn52

private def n53 : State := ⟨[⟨20,16,5⟩,⟨20,21,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn53 : Tree :=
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
private theorem pn53 : finish [true,true,true,false] n53 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n53 3 2 2 2 [2] tn53 (by rfl)

theorem ds20123x53 : oppositePlan ⟨[⟨20,16,5⟩,⟨20,21,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn53

private def n54 : State := ⟨[⟨20,28,5⟩,⟨20,21,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn54 : Tree :=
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
private theorem pn54 : finish [true,true,true,false] n54 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n54 3 2 2 2 [2] tn54 (by rfl)

theorem ds20123x54 : oppositePlan ⟨[⟨20,28,5⟩,⟨20,21,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn54

private def n55 : State := ⟨[⟨20,84,5⟩,⟨20,21,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩
private def tn55 : Tree :=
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
private theorem pn55 : finish [true,true,true,false] n55 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n55 3 2 2 2 [2] tn55 (by rfl)

theorem ds20123x55 : oppositePlan ⟨[⟨20,84,5⟩,⟨20,21,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn55

private def n56 : State := ⟨[⟨20,21,5⟩,⟨20,22,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn56 : Tree :=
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
private theorem pn56 : finish [true,true,true,false] n56 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n56 3 2 2 2 [2] tn56 (by rfl)

theorem ds20123x56 : oppositePlan ⟨[⟨20,21,5⟩,⟨20,22,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn56

private def n57 : State := ⟨[⟨20,16,5⟩,⟨20,22,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn57 : Tree :=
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
private theorem pn57 : finish [true,true,true,false] n57 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n57 3 2 2 2 [2] tn57 (by rfl)

theorem ds20123x57 : oppositePlan ⟨[⟨20,16,5⟩,⟨20,22,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn57

private def n58 : State := ⟨[⟨20,28,5⟩,⟨20,22,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn58 : Tree :=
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
private theorem pn58 : finish [true,true,true,false] n58 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n58 3 2 2 2 [2] tn58 (by rfl)

theorem ds20123x58 : oppositePlan ⟨[⟨20,28,5⟩,⟨20,22,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn58

private def n59 : State := ⟨[⟨20,84,5⟩,⟨20,22,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩
private def tn59 : Tree :=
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
private theorem pn59 : finish [true,true,true,false] n59 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n59 3 2 2 2 [2] tn59 (by rfl)

theorem ds20123x59 : oppositePlan ⟨[⟨20,84,5⟩,⟨20,22,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn59

private def n60 : State := ⟨[⟨20,21,5⟩,⟨20,16,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn60 : Tree :=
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
private theorem pn60 : finish [true,true,true,false] n60 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n60 3 2 2 2 [2] tn60 (by rfl)

theorem ds20123x60 : oppositePlan ⟨[⟨20,21,5⟩,⟨20,16,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn60

private def n61 : State := ⟨[⟨20,22,5⟩,⟨20,16,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn61 : Tree :=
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
private theorem pn61 : finish [true,true,true,false] n61 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n61 3 2 2 2 [2] tn61 (by rfl)

theorem ds20123x61 : oppositePlan ⟨[⟨20,22,5⟩,⟨20,16,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn61

private def n62 : State := ⟨[⟨20,28,5⟩,⟨20,16,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn62 : Tree :=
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
private theorem pn62 : finish [true,true,true,false] n62 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n62 3 2 2 2 [2] tn62 (by rfl)

theorem ds20123x62 : oppositePlan ⟨[⟨20,28,5⟩,⟨20,16,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn62

private def n63 : State := ⟨[⟨20,84,5⟩,⟨20,16,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩
private def tn63 : Tree :=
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
private theorem pn63 : finish [true,true,true,false] n63 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n63 3 2 2 2 [2] tn63 (by rfl)

theorem ds20123x63 : oppositePlan ⟨[⟨20,84,5⟩,⟨20,16,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn63

private def n64 : State := ⟨[⟨20,21,5⟩,⟨20,28,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn64 : Tree :=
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
private theorem pn64 : finish [true,true,true,false] n64 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n64 3 2 2 2 [2] tn64 (by rfl)

theorem ds20123x64 : oppositePlan ⟨[⟨20,21,5⟩,⟨20,28,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn64

private def n65 : State := ⟨[⟨20,22,5⟩,⟨20,28,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn65 : Tree :=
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
private theorem pn65 : finish [true,true,true,false] n65 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n65 3 2 2 2 [2] tn65 (by rfl)

theorem ds20123x65 : oppositePlan ⟨[⟨20,22,5⟩,⟨20,28,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn65

private def n66 : State := ⟨[⟨20,16,5⟩,⟨20,28,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩
private def tn66 : Tree :=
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
private theorem pn66 : finish [true,true,true,false] n66 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n66 3 2 2 2 [2] tn66 (by rfl)

theorem ds20123x66 : oppositePlan ⟨[⟨20,16,5⟩,⟨20,28,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],6,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn66

private def n67 : State := ⟨[⟨20,84,5⟩,⟨20,28,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩
private def tn67 : Tree :=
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
private theorem pn67 : finish [true,true,true,false] n67 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n67 3 2 2 2 [2] tn67 (by rfl)

theorem ds20123x67 : oppositePlan ⟨[⟨20,84,5⟩,⟨20,28,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn67

private def n68 : State := ⟨[⟨20,21,5⟩,⟨20,84,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩
private def tn68 : Tree :=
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
private theorem pn68 : finish [true,true,true,false] n68 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n68 3 2 2 2 [2] tn68 (by rfl)

theorem ds20123x68 : oppositePlan ⟨[⟨20,21,5⟩,⟨20,84,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn68

private def n69 : State := ⟨[⟨20,22,5⟩,⟨20,84,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩
private def tn69 : Tree :=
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
private theorem pn69 : finish [true,true,true,false] n69 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n69 3 2 2 2 [2] tn69 (by rfl)

theorem ds20123x69 : oppositePlan ⟨[⟨20,22,5⟩,⟨20,84,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn69

private def n70 : State := ⟨[⟨20,16,5⟩,⟨20,84,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩
private def tn70 : Tree :=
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
private theorem pn70 : finish [true,true,true,false] n70 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n70 3 2 2 2 [2] tn70 (by rfl)

theorem ds20123x70 : oppositePlan ⟨[⟨20,16,5⟩,⟨20,84,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn70

private def n71 : State := ⟨[⟨20,28,5⟩,⟨20,84,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩
private def tn71 : Tree :=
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
private theorem pn71 : finish [true,true,true,false] n71 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n71 3 2 2 2 [2] tn71 (by rfl)

theorem ds20123x71 : oppositePlan ⟨[⟨20,28,5⟩,⟨20,84,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],7,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn71

private def n72 : State := ⟨[⟨20,148,5⟩,⟨20,84,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],8,7⟩
private def tn72 : Tree :=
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
.reject 836141,
.reject 836141,
.reject 1360821,
.reject 836141]
private theorem pn72 : finish [true,true,true,false] n72 3 2 2 2 [2] = false :=
  verify_sound [true,true,true,false] n72 3 2 2 2 [2] tn72 (by rfl)

theorem ds20123x72 : oppositePlan ⟨[⟨20,148,5⟩,⟨20,84,3⟩,⟨20,52,2⟩,⟨8,0,0⟩,⟨0,2,1⟩,⟨2,3,2⟩,⟨3,1,3⟩,⟨1,0,4⟩,⟨0,4,5⟩,⟨4,20,6⟩],8,7⟩ (sevenRoute 20 true) 2 (dPlan 20 true 2 3) = false := pn72

end RainbowSix.Cert
