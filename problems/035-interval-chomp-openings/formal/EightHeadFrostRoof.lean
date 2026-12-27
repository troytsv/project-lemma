import EightHeadFrostCopy
import EightHeadFrostView
namespace Interval.Eight.Frost
open Cube Rim
noncomputable section
variable {a b d e g h i j l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 2100000
set_option maxRecDepth 80000


variable (lo:31≤a) (hy:y=2∨y=4) (f:Fibre a y P m w)

include lo hy f
theorem odd_ok (o:a%2=1):
    (odd y).testBit m ↔ pop P 6 (a-7)%2=1 := by
  have act (j) (l:j<y+1) : (plane (11+j) (12+y)).testBit m ↔ P (6+j):=by
    rw [plane_ok _ _ _ (by omega),Bool.and_eq_true,decide_eq_true_eq,and_iff_right f.ms,
      f.read _ (by omega),slot,ite_eq_right (by omega),ite_eq_right (by omega),show 11+j-5=6+j by omega]
  rw [odd,Nat.testBit_xor,sky_ok f.ms,Bool.true_xor,Bool.not_eq_true',←Bool.not_eq_true,
      flip_eq act,Rim.popAdd P (l:=6) (j:=6+(y+1)) (r:=a-7) (by omega) (by omega),
      popfull (l:=6+(y+1)) (r:=a-7) (by intro z i j;exact f.core z (by omega) (by omega))]
  omega

theorem many : 4≤pop P 6 (a-16) := by
  have q:=Rim.popAdd P (l:=6) (j:=y+7) (r:=a-16) (by omega) (by omega)
  rw [popfull (l:=y+7) (r:=a-16) (by intro z i j;exact f.core z i (by omega))] at q
  omega

omit lo in
theorem finalRoof (h:w=0) : Roof a P:=by
  intro x p
  rcases f.cap x p with b|⟨l,u⟩
  · omega
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le l
  have :=(f.high _ (by omega:j<7)).mpr p
  simp [h] at this

omit lo in
theorem roof_after (l:y+7≤x) (u:x<a-6+y) : Roof a (cut a 8 P x):=by
  intro z q
  have :=f.cap z q.1
  have d:=q.2
  unfold D at d;omega
end
end Interval.Eight.Frost
