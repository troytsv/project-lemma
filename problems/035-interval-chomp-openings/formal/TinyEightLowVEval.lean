import TinyEightLowVStep
namespace Interval.Eight.Rock.V
open Cube
noncomputable section
variable {a g t u n v i j k m x y z r e f b d p h l : Nat} {P Q : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 120000

theorem existsBit (F:Nat→Bool) (k:Nat) : has F k ↔ ∃ i,i<k ∧ F i := by
  induction k with
  | zero => simp [has]
  | succ k ih =>
    rw [has,Bool.or_eq_true,ih]
    constructor
    · rintro (p|⟨i,l,q⟩)
      · exact ⟨k,by omega,p⟩
      exact ⟨i,by omega,q⟩
    rintro ⟨i,l,p⟩
    by_cases e:i=k
    · exact .inl (e ▸ p)
    exact .inr ⟨i,by omega,p⟩

namespace Sheet
variable (s:Sheet a P t h u n v)
include s

theorem down (gone:v=0) : ∀ z,P z→z<a+6 ∨ 2*a-7≤z ∧ z<2*a := by
  intro z p
  rcases s.cap z p with l|⟨l,r⟩
  · exact .inl l
  by_cases w:z<2*a
  · exact .inr ⟨l,w⟩
  have b:=(s.rv (by omega:z-2*a<5)).mpr (by rwa [Nat.add_sub_of_le (by omega)])
  rw [gone,Nat.zero_testBit] at b
  contradiction

theorem low (gone:v=0) (out:n=0) : Roof a P := by
  intro z p
  rcases s.down gone z p with l|⟨l,r⟩
  · exact l
  have b:=(s.rn (by omega:z-(2*a-7)<7)).mpr (by rwa [Nat.add_sub_of_le l])
  rw [out,Nat.zero_testBit] at b
  contradiction

theorem eval (lo:31≤a) (odd:a%2=1) (hg:g=3 ∨ g=4)
    (plenty:2≤pop P 6 (a-16) ∧ (pop P 6 (a-16)=2 → pop P (a-16) (a-7)=9))
    (eq:pop P 6 (a-7)%2=d)
    (ih:0<v → (Loss a 8 (Regular.mark a g) P ↔ accepted g t u n v)) :
    Loss a 8 (Regular.mark a g) P ↔ result g t h u n v d := by
  unfold result
  split
  · next gone =>
      split
      · next out =>
          exact terminalSmall lo hg (s.view lo) (s.low gone out) plenty.1 plenty.2 eq
      obtain ⟨lim,no,tail⟩:=s.last
      exact Rock.loss lo odd hg s.front (s.down gone) lim no tail (s.view lo) s.en (by omega)
  exact ih (by omega)
end Sheet


end
end Interval.Eight.Rock.V

