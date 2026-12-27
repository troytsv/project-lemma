import TinyFiveJoin
import TinyFiveSevenV0101
import TinyFiveSevenV0102
import TinyFiveSevenV0103
import TinyFiveSevenV0201
import TinyFiveSevenV0202
import TinyFiveSevenV0203
import TinyFiveSevenV0204
import TinyFiveSevenV0301
import TinyFiveSevenV0302
import TinyFiveSevenV0303
import TinyFiveSevenV0304
import TinyFiveSevenV0305
import TinyFiveSevenV0401
import TinyFiveSevenV0402
import TinyFiveSevenV0403
import TinyFiveSevenV0404
import TinyFiveSevenV0405
import TinyFiveSevenV0406
import TinyFiveSevenV0501
import TinyFiveSevenV0502
import TinyFiveSevenV0503
import TinyFiveSevenV0504
import TinyFiveSevenV0505
import TinyFiveSevenV0506
import TinyFiveSevenV0507
import TinyFiveSevenV0601
import TinyFiveSevenV0602
import TinyFiveSevenV0603
import TinyFiveSevenV0604
import TinyFiveSevenV0605
import TinyFiveSevenV0606
import TinyFiveSevenV0607
import TinyFiveSevenV0608
import TinyFiveSevenV0701
import TinyFiveSevenV0702
import TinyFiveSevenV0703
import TinyFiveSevenV0704
import TinyFiveSevenV0705
import TinyFiveSevenV0706
import TinyFiveSevenV0707
import TinyFiveSevenV0708
import TinyFiveSevenV0709
import TinyFiveSevenDomain01
import TinyFiveSevenDomain02
import TinyFiveSevenDomain03
import TinyFiveSevenDomain04
import TinyFiveSevenDomain05
import TinyFiveSevenDomain06
import TinyFiveSevenDomain07
namespace Interval.Rotor.Seven
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000
theorem assembled01 : Sweep model family 1 (1+2) 1 :=
  (@Sweep.add model family 1 2 4 1 (@Sweep.add model family 1 1 3 4 (@Sweep.add model family 1 0 2 3 (@Sweep.start model family 1) V0101.done) V0102.done) V0103.done)
theorem assembled02 : Sweep model family 2 (2+2) 1 :=
  (@Sweep.add model family 2 3 5 1 (@Sweep.add model family 2 2 4 5 (@Sweep.add model family 2 1 3 4 (@Sweep.add model family 2 0 2 3 (@Sweep.start model family 2) V0201.done) V0202.done) V0203.done) V0204.done)
theorem assembled03 : Sweep model family 3 (3+2) 1 :=
  (@Sweep.add model family 3 4 6 1 (@Sweep.add model family 3 3 5 6 (@Sweep.add model family 3 2 4 5 (@Sweep.add model family 3 1 3 4 (@Sweep.add model family 3 0 2 3 (@Sweep.start model family 3) V0301.done) V0302.done) V0303.done) V0304.done) V0305.done)
theorem assembled04 : Sweep model family 4 (4+2) 1 :=
  (@Sweep.add model family 4 5 5 1 (@Sweep.add model family 4 4 4 5 (@Sweep.add model family 4 3 3 4 (@Sweep.add model family 4 2 2 3 (@Sweep.add model family 4 1 2 2 (@Sweep.add model family 4 0 2 2 (@Sweep.start model family 4) V0401.done) V0402.done) V0403.done) V0404.done) V0405.done) V0406.done)
theorem assembled05 : Sweep model family 5 (5+2) 1 :=
  (@Sweep.add model family 5 6 6 1 (@Sweep.add model family 5 5 5 6 (@Sweep.add model family 5 4 4 5 (@Sweep.add model family 5 3 3 4 (@Sweep.add model family 5 2 2 3 (@Sweep.add model family 5 1 2 2 (@Sweep.add model family 5 0 2 2 (@Sweep.start model family 5) V0501.done) V0502.done) V0503.done) V0504.done) V0505.done) V0506.done) V0507.done)
theorem assembled06 : Sweep model family 6 (6+2) 1 :=
  (@Sweep.add model family 6 7 5 1 (@Sweep.add model family 6 6 4 5 (@Sweep.add model family 6 5 3 4 (@Sweep.add model family 6 4 2 3 (@Sweep.add model family 6 3 2 2 (@Sweep.add model family 6 2 2 2 (@Sweep.add model family 6 1 2 2 (@Sweep.add model family 6 0 2 2 (@Sweep.start model family 6) V0601.done) V0602.done) V0603.done) V0604.done) V0605.done) V0606.done) V0607.done) V0608.done)
theorem assembled07 : Sweep model family 7 (7+2) 1 :=
  (@Sweep.add model family 7 8 6 1 (@Sweep.add model family 7 7 5 6 (@Sweep.add model family 7 6 4 5 (@Sweep.add model family 7 5 3 4 (@Sweep.add model family 7 4 2 3 (@Sweep.add model family 7 3 2 2 (@Sweep.add model family 7 2 2 2 (@Sweep.add model family 7 1 2 2 (@Sweep.add model family 7 0 2 2 (@Sweep.start model family 7) V0701.done) V0702.done) V0703.done) V0704.done) V0705.done) V0706.done) V0707.done) V0708.done) V0709.done)
theorem all_attacks (k : Nat) (low : 1≤k) (high : k≤model.last) : Sweep model family k (k+2) 1 := by
  change k≤7 at high
  have h : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact assembled01
  · exact assembled02
  · exact assembled03
  · exact assembled04
  · exact assembled05
  · exact assembled06
  · exact assembled07
theorem recurrence {a : Nat} (ha : Fits model a) : WordRule model a (predicts model family a) := by
  apply certifiedByRows ha all_attacks
  intro k H g
  have low := g.1
  have high : k ≤ 7 := g.2.1
  have h : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact domain_coverage ha g domain01
  · exact domain_coverage ha g domain02
  · exact domain_coverage ha g domain03
  · exact domain_coverage ha g domain04
  · exact domain_coverage ha g domain05
  · exact domain_coverage ha g domain06
  · exact domain_coverage ha g domain07
#print axioms recurrence
end Interval.Rotor.Seven
