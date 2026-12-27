import ForkDryFanOneWalk
namespace Screen.DuoPass.FanFifth.DryOne
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y b t g d n z : Nat} {P Q F B : Board}
open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass

structure Row (a k m g d v t : Nat) (B P:Board) : Prop where
  D : ∀ j,j<a → (P (2*a+j) ↔ j≠k+m)
  Q : ∀ j,j<a → (P (3*a+j) ↔ j≠1 ∧ j≠d ∧ j≠k+m ∧ ¬mark g v t B j)

theorem head (s:Bounds a c k m) (w:Spec k m g d v t B) (r:Row a k m g d v t B P)
    (e:3+2*n+3=m) (st:(x,pop (CrestPass.hole a P) (m+1) (k+1))∈rim) :
    header n (joint a k P) x=state k g d v t (3+2*n) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.odd;have :=s.e
  have :=w.r;have :=w.l;have :=w.u;have :=w.p
  have no (z) (h:m-2≤z) : ¬mark g v t B z := by
    have b:¬B z:=fun b=>by have:=w.b _ b;omega
    simp only [mark,b,false_or];omega
  have hi (z) (l:m-2≤z) (u:z≤m) : joint a k P z=
      ⟨decide (d≠z),true,decide (z≠m),decide (z≠m)⟩ := by
    simp only [joint,Joint.mk.injEq]
    refine ⟨Bool.eq_iff_iff.mpr ?_,onB.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩
    · rw [onB,r.Q _ (by omega),and_iff_left (no z l),decide_eq_true_eq];omega
    · rw [r.D _ (by omega)];omega
    · rw [onB,Nat.add_assoc,r.Q _ (by omega),and_iff_left (no _ (by omega)),decide_eq_true_eq];omega
    rw [onB,Nat.add_assoc,r.D _ (by omega),decide_eq_true_eq];omega
  have count (z) (l:m+1≤z) (u:z<k+1) : CrestPass.hole a P z ↔ z=d := by
    rw [CrestPass.hole,r.Q _ (by omega),and_iff_left (no _ (by omega))];omega
  rw [header,e,show 3+2*n+2=m-1 by omega,show 3+2*n+1=m-2 by omega,hi _ (by omega) (by omega),
    hi _ (by omega) (by omega),hi _ (by omega) (by omega),
    decide_eq_false (show ¬m≠m by omega),decide_eq_true (show m-1≠m by omega),
    decide_eq_true (show m-2≠m by omega),state,stage,ite_eq_left (by omega:g≤3+2*n)]
  have sel : x=7 ∧ (d≤m ∨ k<d) ∨ (x=15 ∨ x=16) ∧ m<d ∧ d≤k := by
    by_cases t:m<d ∧ d≤k
    · rw [popSingle (x:=d) (by omega) (by omega) ((count _ (by omega) (by omega)).mpr rfl)
        (fun z l u=>(count _ l u).mp)] at st
      simp [rim] at st;omega
    rw [pop0 (by intro z l u h;have:=(count _ l u).mp h;omega)] at st
    simp [rim] at st;omega
  rcases sel with ⟨rfl,y⟩ | ⟨(rfl|rfl),y⟩
  all_goals unfold pending
  case inr.inl => rw [decide_eq_true (show d≠m by omega),decide_eq_true (show d≠m-1 by omega),decide_eq_true (show d≠m-2 by omega),ite_eq_right (by omega:¬(k<d ∧ d≤k+(3+2*n)))];decide +kernel
  case inr.inr => rw [decide_eq_true (show d≠m by omega),decide_eq_true (show d≠m-1 by omega),decide_eq_true (show d≠m-2 by omega),ite_eq_right (by omega:¬(k<d ∧ d≤k+(3+2*n)))];decide +kernel
  rcases (by omega:d=m ∨ d=m-1 ∨ d=m-2 ∨ k<d) with h|h|h|h
  · rw [decide_eq_false (show ¬d≠m by omega),decide_eq_true (show d≠m-1 by omega),decide_eq_true (show d≠m-2 by omega),ite_eq_right (by omega:¬(k<d ∧ d≤k+(3+2*n)))];decide +kernel
  · rw [decide_eq_true (show d≠m by omega),decide_eq_false (show ¬d≠m-1 by omega),decide_eq_true (show d≠m-2 by omega),ite_eq_right (by omega:¬(k<d ∧ d≤k+(3+2*n)))];decide +kernel
  · rw [decide_eq_true (show d≠m by omega),decide_eq_true (show d≠m-1 by omega),decide_eq_false (show ¬d≠m-2 by omega),ite_eq_right (by omega:¬(k<d ∧ d≤k+(3+2*n)))];decide +kernel
  · rw [decide_eq_true (show d≠m by omega),decide_eq_true (show d≠m-1 by omega),decide_eq_true (show d≠m-2 by omega),ite_eq_left (by omega:(k<d ∧ d≤k+(3+2*n)))];decide +kernel

end
end Screen.DuoPass.FanFifth.DryOne

