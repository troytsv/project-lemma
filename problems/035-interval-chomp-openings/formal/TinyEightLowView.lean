import TinyEightLowState
namespace Interval.Eight.Rock
open Cube
noncomputable section
variable {a g i j k l m n r x y z b d : Nat} {P Q : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 120000

def head (i z : Nat) := pos i (z%2^(i+6))
theorem forced (l:j<7) : ((126 + d0 i).testBit j ↔ j≠0 ∨ i=6) := by
  have f : ∀ k:Fin 7, (126:Nat).testBit k.val ↔ k.val≠0 := by decide
  have g : ∀ k:Fin 7, (127:Nat).testBit k.val = true := by decide
  by_cases e:i=6
  · rw [d0,ite_eq_left e];exact iff_of_true (g ⟨j,l⟩) (.inr e)
  rw [d0,ite_eq_right e,or_iff_left e];exact f ⟨j,l⟩

theorem readHead (u:i≤6) (v:z<2^(i+6)) :
    pos i z<2^19 ∧ ∀ j,j<19 → ((pos i z).testBit j ↔
      (if j<i then z.testBit j=true else if j<i+7 then j≠i ∨ i=6 else z.testBit (j-7)=true)) := by
  have b:=Nat.mod_lt z (Nat.two_pow_pos i)
  have c:126+d0 i<2^7:=by unfold d0;split <;> decide
  have d:=concat c ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)).mpr
    (by rw [Nat.mul_comm,←Nat.pow_add];exact v):z/2^i<2^6)
  refine ⟨Nat.lt_of_lt_of_le (concat b d) (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  intro j h
  rw [pos,Nat.add_comm,Nat.testBit_two_pow_mul_add _ b,Nat.testBit_mod_two_pow,
    Nat.add_comm (126+d0 i),Nat.testBit_two_pow_mul_add _ c,Nat.testBit_div_two_pow]
  by_cases l:j<i
  · simp [l]
  by_cases e:j<i+7
  · simp [l,e,show j-i<7 by omega,forced (by omega:j-i<7),show j-i≠0 ↔ j≠i by omega]
  simp [l,e,show ¬j-i<7 by omega,show j-i-7+i=j-7 by omega]

namespace State
variable (s : State a i P z)
include s

theorem view : View a P (head i z) := by
  have lo:=s.lo;have u:=s.limit
  obtain ⟨h,r⟩:=readHead u (Nat.mod_lt z (Nat.two_pow_pos _))
  refine ⟨h,?_⟩
  intro j l
  rw [head,r _ l]
  split
  · rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,and_iff_right (by omega),s.bits j (by omega)]
    rw [show site a i j=cell a j by unfold site cell;split <;> first|omega|split <;> omega]
  split
  · by_cases q:j=i ∧ i≠6
    · rw [show cell a j=i by unfold cell;split <;> omega]
      exact iff_of_false (by omega) s.hole
    exact iff_of_true (by omega) (s.middle _ (by unfold cell;split <;> omega) (by unfold cell;split <;> omega))
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,s.bits _ (by omega)]
  by_cases b:j-7<i+6
  · rw [and_iff_right b]
    rw [show site a i (j-7)=cell a j by unfold site cell;split <;> split <;> first|omega|split <;> omega]
  exact iff_of_false (by omega) (s.gap _ (by unfold cell;split <;> omega) (by unfold cell;split <;> omega))

theorem many : 4 ≤ pop P 6 (a-16) := by
  have :=s.lo;have :=s.limit
  have b:=Rim.popAdd P (l:=6) (j:=7) (r:=a-16) (by omega) (by omega)
  have f:=popfull (P:=P) (l:=7) (r:=a-16) (fun z l v=>s.middle z (by omega) (by omega))
  omega

theorem parity : pop P 6 (a-7)%2=d0 i := by
  have :=s.lo;have :=s.limit;have :=s.odd
  by_cases e:i=6
  · rw [d0,ite_eq_left e,Rim.popAdd P (j:=7) (by omega) (by omega),
      pop0 (P:=P) (l:=6) (r:=7) (fun z l u p=>s.hole ((show z=i by omega) ▸ p)),
      popfull (fun z l u=>s.middle z (by omega) (by omega))]
    omega
  rw [d0,ite_eq_right e,popfull (fun z l u=>s.middle z (by omega) (by omega))]
  omega

theorem vacant (j0:i≤j) (_j1:j≤6) :
    z<2^(6+j) ↔ ∀ y,2*a-7+j≤y → ¬P y := by
  have :=s.lo
  constructor
  · intro e y l p
    have :=s.cap y p
    let k:=y-(2*a-13)
    have hk:k<13:=by unfold k;omega
    have q:=(s.bits k hk).mpr (by rw [site,ite_eq_right (by unfold k;omega),
      ite_eq_right (by unfold k;omega),show 2*a-13+k=y by unfold k;omega];exact p)
    have := Nat.pow_le_pow_right (by decide:0<2) (by unfold k;omega:6+j≤k)
    exact Nat.not_lt.mpr (Nat.le_trans this (Nat.ge_two_pow_of_testBit q)) e
  intro off
  have eq:z=z%2^(6+j):=by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow]
    by_cases t:k<6+j
    · simp [t]
    have no:¬z.testBit k:=by
      by_cases v:k<13
      · exact fun q=>off _ (by unfold site;split <;> first|omega|split <;> omega) ((s.bits _ v).mp q)
      have := Nat.pow_le_pow_right (by decide:0<2) (by omega:13≤k)
      exact fun q=>(Nat.not_lt.mpr (Nat.le_trans this (Nat.ge_two_pow_of_testBit q))) s.small
    simp [t,Bool.eq_false_iff.mpr no]
  exact eq.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos _)

theorem support (l:i<j) (u:j≤6) (high:2^(6+j)≤z) : z.testBit (j-1) := by
  have :=s.lo
  apply (s.bits _ (by omega)).mpr
  rw [site,ite_eq_right (by omega),ite_eq_left (by omega)]
  apply Classical.byContradiction
  intro h
  apply Nat.not_lt.mpr high
  apply (s.vacant (by omega) u).mpr
  intro y e p
  have :=s.cap y p
  exact h (s.front.2.2 _ p _ trivial (by unfold D;omega))

theorem valid : ¬(bad i).testBit z := by
  rw [bad_at s.small]
  rintro ⟨j,l,u,h,n⟩
  exact n (s.support l u h)

end State
#print axioms State.view
#print axioms State.valid

end
end Interval.Eight.Rock
