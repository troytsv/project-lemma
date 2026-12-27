import TinyNineJoin
import TinyNineV0101
import TinyNineV0102
import TinyNineV0103
import TinyNineV0201
import TinyNineV0202
import TinyNineV0203
import TinyNineV0204
import TinyNineV0301
import TinyNineV0302
import TinyNineV0303
import TinyNineV0304
import TinyNineV0305
import TinyNineV0401
import TinyNineV0402
import TinyNineV0403
import TinyNineV0404
import TinyNineV0405
import TinyNineV0406
import TinyNineV0501
import TinyNineV0502
import TinyNineV0503
import TinyNineV0504
import TinyNineV0505
import TinyNineV0506
import TinyNineV0507
import TinyNineV0601
import TinyNineV0602
import TinyNineV0603
import TinyNineV0604
import TinyNineV0605
import TinyNineV0606
import TinyNineV0607
import TinyNineV0608
import TinyNineV0701
import TinyNineV0702
import TinyNineV0703
import TinyNineV0704
import TinyNineV0705
import TinyNineV0706
import TinyNineV0707
import TinyNineV0708
import TinyNineV0709
import TinyNineDomain01
import TinyNineDomain02
import TinyNineDomain03
import TinyNineDomain04
import TinyNineDomain05
import TinyNineDomain06
import TinyNineDomain07
open Interval.Rotor (Form Fits Matrix norm)
namespace Interval.Crank.Nine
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
  (@Sweep.add model family 6 7 6 1 (@Sweep.add model family 6 6 5 6 (@Sweep.add model family 6 5 4 5 (@Sweep.add model family 6 4 3 4 (@Sweep.add model family 6 3 2 3 (@Sweep.add model family 6 2 2 2 (@Sweep.add model family 6 1 2 2 (@Sweep.add model family 6 0 2 2 (@Sweep.start model family 6) V0601.done) V0602.done) V0603.done) V0604.done) V0605.done) V0606.done) V0607.done) V0608.done)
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
  apply certifiedByRows ha (by decide) all_attacks
  intro k H g
  have low := g.1
  have high : k ≤ 7 := g.2.1
  have h : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact domain_coverage ha (by decide) g domain01
  · exact domain_coverage ha (by decide) g domain02
  · exact domain_coverage ha (by decide) g domain03
  · exact domain_coverage ha (by decide) g domain04
  · exact domain_coverage ha (by decide) g domain05
  · exact domain_coverage ha (by decide) g domain06
  · exact domain_coverage ha (by decide) g domain07
#print axioms recurrence
end Interval.Crank.Nine
