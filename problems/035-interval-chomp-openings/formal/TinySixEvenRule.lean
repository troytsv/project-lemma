import TinySixNearby
import RotorStartEven
import TinySixEvenV0101Stage2
import TinySixEvenRun01
import TinySixEvenRun02
import TinySixEvenV0201Stage7
import TinySixEvenV0202Stage6
import TinySixEvenV0203Stage5
import TinySixEvenV0204Stage3
import TinySixEvenV0301Stage2
import TinySixEvenV0302Stage3
import TinySixEvenRun03
import TinySixEvenRun04
import TinySixEvenRun05
import TinySixEvenV0404Stage3
import TinySixEvenV0405Stage2
import TinySixEvenRun06
import TinySixEvenRun07
import TinySixEvenV0504Stage4
import TinySixEvenV0505Stage3
import TinySixEvenV0506Stage3
import TinySixEvenV0507Stage2
import TinySixEvenRun08
import TinySixEvenRun09
import TinySixEvenRun10
import TinySixEvenRun11
import TinySixEvenRun12
import TinySixEvenRun13
import TinySixEvenRun14
import TinySixEvenRun15
import TinySixEvenRun16
import TinySixEvenV0807Stage2
import TinySixEvenV0808Stage3
import TinySixEvenV0809Stage2
import TinySixEvenRun17
import TinySixEvenRun18
import TinySixEvenV0908Stage4
import TinySixEvenV0909Stage3
import TinySixEvenV0910Stage2
import TinySixEvenRun19
import TinySixEvenRun20
import TinySixEvenRun21
import TinySixEvenRun22
import TinySixEvenRun23
import TinySixEvenRun24
import TinySixEvenRun25
import TinySixEvenRun26
import TinySixEvenRun27
import TinySixEvenRun28
import TinySixEvenV1212Stage3
import TinySixEvenV1213Stage3
import TinySixEvenRun29
import TinySixEvenRun30
import TinySixEvenV1312Stage5
import TinySixEvenV1313Stage3
import TinySixEvenV1314Stage2
import TinySixEvenV1315Stage2
import TinySixEvenRun31
import TinySixEvenRun32
import TinySixEvenV1415Stage2
import TinySixEvenRun33
import TinySixEvenRun34
import TinySixEvenRun35
import TinySixEvenV1515Stage2
import TinySixEvenV1516Stage2
import TinySixEvenRun36
import TinySixEvenRun37
import TinySixEvenRun38
import TinySixEvenRun39
import TinySixEvenRun40
import TinySixEvenRun41
import TinySixEvenRun42
import TinySixEvenRun43
import TinySixEvenRun44
import TinySixEvenDomain01
import TinySixEvenDomain02
import TinySixEvenDomain03
import TinySixEvenDomain04
import TinySixEvenDomain05
import TinySixEvenDomain06
import TinySixEvenDomain07
import TinySixEvenDomain08
import TinySixEvenDomain09
import TinySixEvenDomain10
import TinySixEvenDomain11
import TinySixEvenDomain12
import TinySixEvenDomain13
import TinySixEvenDomain14
import TinySixEvenDomain15
import TinySixEvenDomain16
import TinySixEvenDomain17
namespace Interval.Rotor.SixEven
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000
theorem assembled01 : Nearby model family 1 (1+2) 1 :=
  (@Nearby.add model family 1 2 4 1 (@Nearby.add model family 1 1 3 4 (@Nearby.add model family 1 0 2 3 (@Nearby.start model family 1) V0101.done) V0102.done) V0103.done)
theorem assembled02 : Nearby model family 2 (2+2) 1 :=
  (@Nearby.add model family 2 3 5 1 (@Nearby.add model family 2 2 4 5 (@Nearby.add model family 2 1 3 4 (@Nearby.add model family 2 0 2 3 (@Nearby.start model family 2) V0201.done) V0202.done) V0203.done) V0204.done)
theorem assembled03 : Nearby model family 3 (3+2) 1 :=
  (@Nearby.add model family 3 4 6 1 (@Nearby.add model family 3 3 5 6 (@Nearby.add model family 3 2 4 5 (@Nearby.add model family 3 1 3 4 (@Nearby.add model family 3 0 2 3 (@Nearby.start model family 3) V0301.done) V0302.done) V0303.done) V0304.done) V0305.done)
theorem assembled04 : Nearby model family 4 (4+2) 1 :=
  (@Nearby.add model family 4 5 6 1 (@Nearby.add model family 4 4 5 6 (@Nearby.add model family 4 3 4 5 (@Nearby.add model family 4 2 3 4 (@Nearby.add model family 4 1 2 3 (@Nearby.start model family 4) V0402.done) V0403.done) V0404.done) V0405.done) V0406.done)
theorem assembled05 : Nearby model family 5 (5+2) 1 :=
  (@Nearby.add model family 5 6 6 1 (@Nearby.add model family 5 5 5 6 (@Nearby.add model family 5 4 4 5 (@Nearby.add model family 5 3 3 4 (@Nearby.add model family 5 2 2 3 (@Nearby.start model family 5) V0503.done) V0504.done) V0505.done) V0506.done) V0507.done)
theorem assembled06 : Nearby model family 6 (6+2) 1 :=
  (@Nearby.add model family 6 7 6 1 (@Nearby.add model family 6 6 5 6 (@Nearby.add model family 6 5 4 5 (@Nearby.add model family 6 4 3 4 (@Nearby.add model family 6 3 2 3 (@Nearby.start model family 6) V0604.done) V0605.done) V0606.done) V0607.done) V0608.done)
theorem assembled07 : Nearby model family 7 (7+2) 1 :=
  (@Nearby.add model family 7 8 6 1 (@Nearby.add model family 7 7 5 6 (@Nearby.add model family 7 6 4 5 (@Nearby.add model family 7 5 3 4 (@Nearby.add model family 7 4 2 3 (@Nearby.start model family 7) V0705.done) V0706.done) V0707.done) V0708.done) V0709.done)
theorem assembled08 : Nearby model family 8 (8+2) 1 :=
  (@Nearby.add model family 8 9 6 1 (@Nearby.add model family 8 8 5 6 (@Nearby.add model family 8 7 4 5 (@Nearby.add model family 8 6 3 4 (@Nearby.add model family 8 5 2 3 (@Nearby.start model family 8) V0806.done) V0807.done) V0808.done) V0809.done) V0810.done)
theorem assembled09 : Nearby model family 9 (9+2) 1 :=
  (@Nearby.add model family 9 10 6 1 (@Nearby.add model family 9 9 5 6 (@Nearby.add model family 9 8 4 5 (@Nearby.add model family 9 7 3 4 (@Nearby.add model family 9 6 2 3 (@Nearby.start model family 9) V0907.done) V0908.done) V0909.done) V0910.done) V0911.done)
theorem assembled10 : Nearby model family 10 (10+2) 1 :=
  (@Nearby.add model family 10 11 6 1 (@Nearby.add model family 10 10 5 6 (@Nearby.add model family 10 9 4 5 (@Nearby.add model family 10 8 3 4 (@Nearby.add model family 10 7 2 3 (@Nearby.start model family 10) V1008.done) V1009.done) V1010.done) V1011.done) V1012.done)
theorem assembled11 : Nearby model family 11 (11+2) 1 :=
  (@Nearby.add model family 11 12 6 1 (@Nearby.add model family 11 11 5 6 (@Nearby.add model family 11 10 4 5 (@Nearby.add model family 11 9 3 4 (@Nearby.add model family 11 8 2 3 (@Nearby.start model family 11) V1109.done) V1110.done) V1111.done) V1112.done) V1113.done)
theorem assembled12 : Nearby model family 12 (12+2) 1 :=
  (@Nearby.add model family 12 13 6 1 (@Nearby.add model family 12 12 5 6 (@Nearby.add model family 12 11 4 5 (@Nearby.add model family 12 10 3 4 (@Nearby.add model family 12 9 2 3 (@Nearby.start model family 12) V1210.done) V1211.done) V1212.done) V1213.done) V1214.done)
theorem assembled13 : Nearby model family 13 (13+2) 1 :=
  (@Nearby.add model family 13 14 6 1 (@Nearby.add model family 13 13 5 6 (@Nearby.add model family 13 12 4 5 (@Nearby.add model family 13 11 3 4 (@Nearby.add model family 13 10 2 3 (@Nearby.start model family 13) V1311.done) V1312.done) V1313.done) V1314.done) V1315.done)
theorem assembled14 : Nearby model family 14 (14+2) 1 :=
  (@Nearby.add model family 14 15 6 1 (@Nearby.add model family 14 14 5 6 (@Nearby.add model family 14 13 4 5 (@Nearby.add model family 14 12 3 4 (@Nearby.add model family 14 11 2 3 (@Nearby.start model family 14) V1412.done) V1413.done) V1414.done) V1415.done) V1416.done)
theorem assembled15 : Nearby model family 15 (15+2) 1 :=
  (@Nearby.add model family 15 16 6 1 (@Nearby.add model family 15 15 5 6 (@Nearby.add model family 15 14 4 5 (@Nearby.add model family 15 13 3 4 (@Nearby.add model family 15 12 2 3 (@Nearby.start model family 15) V1513.done) V1514.done) V1515.done) V1516.done) V1517.done)
theorem assembled16 : Nearby model family 16 (16+2) 1 :=
  (@Nearby.add model family 16 17 6 1 (@Nearby.add model family 16 16 5 6 (@Nearby.add model family 16 15 4 5 (@Nearby.add model family 16 14 3 4 (@Nearby.add model family 16 13 2 3 (@Nearby.start model family 16) V1614.done) V1615.done) V1616.done) V1617.done) V1618.done)
theorem assembled17 : Nearby model family 17 (17+2) 1 :=
  (@Nearby.add model family 17 18 6 1 (@Nearby.add model family 17 17 5 6 (@Nearby.add model family 17 16 4 5 (@Nearby.add model family 17 15 3 4 (@Nearby.add model family 17 14 2 3 (@Nearby.start model family 17) V1715.done) V1716.done) V1717.done) V1718.done) V1719.done)
theorem all_attacks (k : Nat) (low : 1≤k) (high : k≤model.last) : Nearby model family k (k+2) 1 := by
  change k≤17 at high
  have h : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact assembled01
  · exact assembled02
  · exact assembled03
  · exact assembled04
  · exact assembled05
  · exact assembled06
  · exact assembled07
  · exact assembled08
  · exact assembled09
  · exact assembled10
  · exact assembled11
  · exact assembled12
  · exact assembled13
  · exact assembled14
  · exact assembled15
  · exact assembled16
  · exact assembled17
theorem recurrence {a : Nat} (ha : Fits model a) : WordRule model a (predicts model family a) := by
  apply certifiedNearby ha (by decide) labels all_attacks
  intro k H g
  have low := g.1
  have high : k ≤ 17 := g.2.1
  have h : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact domain_coverage ha g domain01
  · exact domain_coverage ha g domain02
  · exact domain_coverage ha g domain03
  · exact domain_coverage ha g domain04
  · exact domain_coverage ha g domain05
  · exact domain_coverage ha g domain06
  · exact domain_coverage ha g domain07
  · exact domain_coverage ha g domain08
  · exact domain_coverage ha g domain09
  · exact domain_coverage ha g domain10
  · exact domain_coverage ha g domain11
  · exact domain_coverage ha g domain12
  · exact domain_coverage ha g domain13
  · exact domain_coverage ha g domain14
  · exact domain_coverage ha g domain15
  · exact domain_coverage ha g domain16
  · exact domain_coverage ha g domain17
theorem exactOpening {a : Nat} (low:54≤a) (par:a%2=0) (x:Nat) :
    JournalSix.opening a 6 x ↔ x=16*a-26 := by
  have h : Fits model a := by
    change 2*6≤a ∧ 13+41≤a ∧ a%2=(13+41)%2
    omega
  exact openings low par (recurrence h) x
#check exactOpening
#print axioms recurrence
#print axioms exactOpening
end Interval.Rotor.SixEven
