import Join
import Domain01
import V0101
import V0102
import V0103
import Domain02
import V0201
import V0202
import V0203
import V0204
import Domain03
import V0301
import V0302
import V0303
import V0304
import V0305
import Domain04
import V0401
import V0402
import V0403
import V0404
import V0405
import V0406
import Domain05
import V0501
import V0502
import V0503
import V0504
import V0505
import V0506
import V0507
import Domain06
import V0601
import V0602
import V0603
import V0604
import V0605
import V0606
import V0607
import V0608
import Domain07
import V0701
import V0702
import V0703
import V0704
import V0705
import V0706
import V0707
import V0708
import V0709
import Domain08
import V0801
import V0802
import V0803
import V0804
import V0805
import V0806
import V0807
import V0808
import V0809
import V0810
import Domain09
import V0901
import V0902
import V0903
import V0904
import V0905
import V0906
import V0907
import V0908
import V0909
import V0910
import V0911
import Domain10
import V1001
import V1002
import V1003
import V1004
import V1005
import V1006
import V1007
import V1008
import V1009
import V1010
import V1011
import V1012

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
namespace Six
theorem assembled01 : Sweep 1 (1+2) 1 :=
  (@Sweep.add 1 2 4 1 (@Sweep.add 1 1 3 4 (@Sweep.add 1 0 2 3 (@Sweep.start 1) Verify.V0101.done) Verify.V0102.done) Verify.V0103.done)
theorem assembled02 : Sweep 2 (2+2) 1 :=
  (@Sweep.add 2 3 5 1 (@Sweep.add 2 2 4 5 (@Sweep.add 2 1 3 4 (@Sweep.add 2 0 2 3 (@Sweep.start 2) Verify.V0201.done) Verify.V0202.done) Verify.V0203.done) Verify.V0204.done)
theorem assembled03 : Sweep 3 (3+2) 1 :=
  (@Sweep.add 3 4 5 1 (@Sweep.add 3 3 4 5 (@Sweep.add 3 2 3 4 (@Sweep.add 3 1 2 3 (@Sweep.add 3 0 2 2 (@Sweep.start 3) Verify.V0301.done) Verify.V0302.done) Verify.V0303.done) Verify.V0304.done) Verify.V0305.done)
theorem assembled04 : Sweep 4 (4+2) 1 :=
  (@Sweep.add 4 5 6 1 (@Sweep.add 4 4 5 6 (@Sweep.add 4 3 4 5 (@Sweep.add 4 2 3 4 (@Sweep.add 4 1 2 3 (@Sweep.add 4 0 2 2 (@Sweep.start 4) Verify.V0401.done) Verify.V0402.done) Verify.V0403.done) Verify.V0404.done) Verify.V0405.done) Verify.V0406.done)
theorem assembled05 : Sweep 5 (5+2) 1 :=
  (@Sweep.add 5 6 5 1 (@Sweep.add 5 5 4 5 (@Sweep.add 5 4 3 4 (@Sweep.add 5 3 2 3 (@Sweep.add 5 2 2 2 (@Sweep.add 5 1 2 2 (@Sweep.add 5 0 2 2 (@Sweep.start 5) Verify.V0501.done) Verify.V0502.done) Verify.V0503.done) Verify.V0504.done) Verify.V0505.done) Verify.V0506.done) Verify.V0507.done)
theorem assembled06 : Sweep 6 (6+2) 1 :=
  (@Sweep.add 6 7 6 1 (@Sweep.add 6 6 5 6 (@Sweep.add 6 5 4 5 (@Sweep.add 6 4 3 4 (@Sweep.add 6 3 2 3 (@Sweep.add 6 2 2 2 (@Sweep.add 6 1 2 2 (@Sweep.add 6 0 2 2 (@Sweep.start 6) Verify.V0601.done) Verify.V0602.done) Verify.V0603.done) Verify.V0604.done) Verify.V0605.done) Verify.V0606.done) Verify.V0607.done) Verify.V0608.done)
theorem assembled07 : Sweep 7 (7+2) 1 :=
  (@Sweep.add 7 8 6 1 (@Sweep.add 7 7 5 6 (@Sweep.add 7 6 4 5 (@Sweep.add 7 5 3 4 (@Sweep.add 7 4 2 3 (@Sweep.add 7 3 2 2 (@Sweep.add 7 2 2 2 (@Sweep.add 7 1 2 2 (@Sweep.add 7 0 2 2 (@Sweep.start 7) Verify.V0701.done) Verify.V0702.done) Verify.V0703.done) Verify.V0704.done) Verify.V0705.done) Verify.V0706.done) Verify.V0707.done) Verify.V0708.done) Verify.V0709.done)
theorem assembled08 : Sweep 8 (8+2) 1 :=
  (@Sweep.add 8 9 6 1 (@Sweep.add 8 8 5 6 (@Sweep.add 8 7 4 5 (@Sweep.add 8 6 3 4 (@Sweep.add 8 5 2 3 (@Sweep.add 8 4 2 2 (@Sweep.add 8 3 2 2 (@Sweep.add 8 2 2 2 (@Sweep.add 8 1 2 2 (@Sweep.add 8 0 2 2 (@Sweep.start 8) Verify.V0801.done) Verify.V0802.done) Verify.V0803.done) Verify.V0804.done) Verify.V0805.done) Verify.V0806.done) Verify.V0807.done) Verify.V0808.done) Verify.V0809.done) Verify.V0810.done)
theorem assembled09 : Sweep 9 (9+2) 1 :=
  (@Sweep.add 9 10 6 1 (@Sweep.add 9 9 5 6 (@Sweep.add 9 8 4 5 (@Sweep.add 9 7 3 4 (@Sweep.add 9 6 2 3 (@Sweep.add 9 5 2 2 (@Sweep.add 9 4 2 2 (@Sweep.add 9 3 2 2 (@Sweep.add 9 2 2 2 (@Sweep.add 9 1 2 2 (@Sweep.add 9 0 2 2 (@Sweep.start 9) Verify.V0901.done) Verify.V0902.done) Verify.V0903.done) Verify.V0904.done) Verify.V0905.done) Verify.V0906.done) Verify.V0907.done) Verify.V0908.done) Verify.V0909.done) Verify.V0910.done) Verify.V0911.done)
theorem assembled10 : Sweep 10 (10+2) 1 :=
  (@Sweep.add 10 11 6 1 (@Sweep.add 10 10 5 6 (@Sweep.add 10 9 4 5 (@Sweep.add 10 8 3 4 (@Sweep.add 10 7 2 3 (@Sweep.add 10 6 2 2 (@Sweep.add 10 5 2 2 (@Sweep.add 10 4 2 2 (@Sweep.add 10 3 2 2 (@Sweep.add 10 2 2 2 (@Sweep.add 10 1 2 2 (@Sweep.add 10 0 2 2 (@Sweep.start 10) Verify.V1001.done) Verify.V1002.done) Verify.V1003.done) Verify.V1004.done) Verify.V1005.done) Verify.V1006.done) Verify.V1007.done) Verify.V1008.done) Verify.V1009.done) Verify.V1010.done) Verify.V1011.done) Verify.V1012.done)

theorem all_attacks (k : Nat) (low : 1≤k) (high : k≤10) : Sweep k (k+2) 1 := by
  have choices : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

/-- Every reachable position after the proposed opening has a consistent losing label. -/
theorem certified (a : Nat) (ha : 39 ≤ a) (ho : a%2=1) : Certified a := by
  refine certifiedByRows ha ho all_attacks ?_ openingOK
  intro k H g
  have low := g.1
  have high := g.2.1
  have choices : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact domain01 ha ho g
  · exact domain02 ha ho g
  · exact domain03 ha ho g
  · exact domain04 ha ho g
  · exact domain05 ha ho g
  · exact domain06 ha ho g
  · exact domain07 ha ho g
  · exact domain08 ha ho g
  · exact domain09 ha ho g
  · exact domain10 ha ho g

/-- With c=6, every odd a ≥ 39 has a winning first move 11a−8. -/
theorem offset_six (a : Nat) (ha : 39 ≤ a) (ho : a%2=1) : wins a 6 (11*a-8) :=
  certified_wins a (by omega) (certified a ha ho)

/-- For each proposed cutoff a larger odd counterexample exists at the same even offset. -/
theorem unbounded (N : Nat) : ∃ a : Nat, N < a ∧ a%2 = 1 ∧ wins a 6 (11*a-8) :=
  ⟨2*N+39,by omega,by omega,offset_six _ (by omega) (by omega)⟩

theorem counterexample : ¬conjecture := refute certified

#print axioms all_attacks
#print axioms certified
#print axioms offset_six
#print axioms unbounded
#print axioms counterexample
end Six
