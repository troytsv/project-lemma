import TinySixNearby
import RotorStartShortOdd
import TinySixShortOddPilot
import TinySixShortOddRun01
import TinySixShortOddRun02
import TinySixShortOddRun03
import TinySixShortOddRun04
import TinySixShortOddRun05
import TinySixShortOddRun06
import TinySixShortOddRun07
import TinySixShortOddRun08
import TinySixShortOddRun09
import TinySixShortOddRun10
import TinySixShortOddRun11
import TinySixShortOddRun12
import TinySixShortOddRun13
import TinySixShortOddRun14
import TinySixShortOddRun15
import TinySixShortOddRun16
import TinySixShortOddRun17
import TinySixShortOddRun18
import TinySixShortOddRun19
import TinySixShortOddRun20
import TinySixShortOddRun21
import TinySixShortOddV0909Stage2
import TinySixShortOddRun22
import TinySixShortOddRun23
import TinySixShortOddRun24
import TinySixShortOddV1009Stage2
import TinySixShortOddV1010Stage2
import TinySixShortOddRun25
import TinySixShortOddRun26
import TinySixShortOddRun27
import TinySixShortOddRun28
import TinySixShortOddV1112Stage2
import TinySixShortOddRun29
import TinySixShortOddV1212Stage3
import TinySixShortOddV1213Stage2
import TinySixShortOddRun30
import TinySixShortOddRun31
import TinySixShortOddDomain01
import TinySixShortOddDomain02
import TinySixShortOddDomain03
import TinySixShortOddDomain04
import TinySixShortOddDomain05
import TinySixShortOddDomain06
import TinySixShortOddDomain07
import TinySixShortOddDomain08
import TinySixShortOddDomain09
import TinySixShortOddDomain10
import TinySixShortOddDomain11
import TinySixShortOddDomain12
namespace Interval.Rotor.SixShortOdd
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000
theorem assembled01 : Nearby model family 1 (1+2) 1 :=
  (@Nearby.add model family 1 2 4 1 (@Nearby.add model family 1 1 3 4 (@Nearby.add model family 1 0 2 3 (@Nearby.start model family 1) V0101.done) V0102.done) V0103.done)
theorem assembled02 : Nearby model family 2 (2+2) 1 :=
  (@Nearby.add model family 2 3 5 1 (@Nearby.add model family 2 2 4 5 (@Nearby.add model family 2 1 3 4 (@Nearby.add model family 2 0 2 3 (@Nearby.start model family 2) V0201.done) V0202.done) V0203.done) V0204.done)
theorem assembled03 : Nearby model family 3 (3+2) 1 :=
  (@Nearby.add model family 3 4 5 1 (@Nearby.add model family 3 3 4 5 (@Nearby.add model family 3 2 3 4 (@Nearby.add model family 3 1 2 3 (@Nearby.add model family 3 0 2 2 (@Nearby.start model family 3) V0301.done) V0302.done) V0303.done) V0304.done) V0305.done)
theorem assembled04 : Nearby model family 4 (4+2) 1 :=
  (@Nearby.add model family 4 5 6 1 (@Nearby.add model family 4 4 5 6 (@Nearby.add model family 4 3 4 5 (@Nearby.add model family 4 2 3 4 (@Nearby.add model family 4 1 2 3 (@Nearby.start model family 4) V0402.done) V0403.done) V0404.done) V0405.done) V0406.done)
theorem assembled05 : Nearby model family 5 (5+2) 1 :=
  (@Nearby.add model family 5 6 5 1 (@Nearby.add model family 5 5 4 5 (@Nearby.add model family 5 4 3 4 (@Nearby.add model family 5 3 2 3 (@Nearby.add model family 5 2 2 2 (@Nearby.start model family 5) V0503.done) V0504.done) V0505.done) V0506.done) V0507.done)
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
theorem all_attacks (k : Nat) (low : 1≤k) (high : k≤model.last) : Nearby model family k (k+2) 1 := by
  change k≤12 at high
  have h : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
theorem recurrence {a : Nat} (ha : Fits model a) : WordRule model a (predicts model family a) := by
  apply certifiedNearby ha (by decide) labels all_attacks
  intro k H g
  have low := g.1
  have high : k ≤ 12 := g.2.1
  have h : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
theorem exactOpening {a : Nat} (low:15≤a) (par:a%2=1) (x:Nat) :
    JournalSix.opening a 6 x ↔ x=11*a-8 := by
  have h : Fits model a := by
    change 2*6≤a ∧ 6+9≤a ∧ a%2=(6+9)%2
    omega
  exact openings low par (recurrence h) x
#check exactOpening
#print axioms recurrence
#print axioms exactOpening
end Interval.Rotor.SixShortOdd
