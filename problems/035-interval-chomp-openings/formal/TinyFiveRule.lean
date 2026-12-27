import TinyFiveJoin
import TinyFivePilot
import TinyFiveRun01
import TinyFiveRun02
import TinyFiveRun03
import TinyFiveRun04
import TinyFiveRun05
import TinyFiveRun06
import TinyFiveRun07
import TinyFiveRun08
import TinyFiveRun09
import TinyFiveRun10
import TinyFiveRun11
import TinyFiveRun12
import TinyFiveDomain01
import TinyFiveDomain02
import TinyFiveDomain03
import TinyFiveDomain04
import TinyFiveDomain05
import TinyFiveDomain06
import TinyFiveDomain07
import TinyFiveDomain08
import TinyFiveDomain09
namespace Interval.Rotor.Five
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
theorem assembled08 : Sweep model family 8 (8+2) 1 :=
  (@Sweep.add model family 8 9 5 1 (@Sweep.add model family 8 8 4 5 (@Sweep.add model family 8 7 3 4 (@Sweep.add model family 8 6 2 3 (@Sweep.add model family 8 5 2 2 (@Sweep.add model family 8 4 2 2 (@Sweep.add model family 8 3 2 2 (@Sweep.add model family 8 2 2 2 (@Sweep.add model family 8 1 2 2 (@Sweep.add model family 8 0 2 2 (@Sweep.start model family 8) V0801.done) V0802.done) V0803.done) V0804.done) V0805.done) V0806.done) V0807.done) V0808.done) V0809.done) V0810.done)
theorem assembled09 : Sweep model family 9 (9+2) 1 :=
  (@Sweep.add model family 9 10 6 1 (@Sweep.add model family 9 9 5 6 (@Sweep.add model family 9 8 4 5 (@Sweep.add model family 9 7 3 4 (@Sweep.add model family 9 6 2 3 (@Sweep.add model family 9 5 2 2 (@Sweep.add model family 9 4 2 2 (@Sweep.add model family 9 3 2 2 (@Sweep.add model family 9 2 2 2 (@Sweep.add model family 9 1 2 2 (@Sweep.add model family 9 0 2 2 (@Sweep.start model family 9) V0901.done) V0902.done) V0903.done) V0904.done) V0905.done) V0906.done) V0907.done) V0908.done) V0909.done) V0910.done) V0911.done)
theorem all_attacks (k : Nat) (low : 1≤k) (high : k≤model.last) : Sweep model family k (k+2) 1 := by
  change k≤9 at high
  have h : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact assembled01
  · exact assembled02
  · exact assembled03
  · exact assembled04
  · exact assembled05
  · exact assembled06
  · exact assembled07
  · exact assembled08
  · exact assembled09
theorem recurrence {a : Nat} (ha : Fits model a) : WordRule model a (predicts model family a) := by
  apply certifiedByRows ha all_attacks
  intro k H g
  have low := g.1
  have high : k ≤ 9 := g.2.1
  have h : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact domain_coverage ha g domain01
  · exact domain_coverage ha g domain02
  · exact domain_coverage ha g domain03
  · exact domain_coverage ha g domain04
  · exact domain_coverage ha g domain05
  · exact domain_coverage ha g domain06
  · exact domain_coverage ha g domain07
  · exact domain_coverage ha g domain08
  · exact domain_coverage ha g domain09
#print axioms recurrence
end Interval.Rotor.Five
