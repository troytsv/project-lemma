import FanFifthRowsPhase
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
namespace Torch
variable {b n : Nat}
def charge (a : Nat) (P : Board) (t : Nat) := pop (CrestPass.hole a P) 1 (t+1)

theorem chargeStep (a : Nat) (P : Board) (t : Nat) :
    charge a P (t+1)=charge a P t+(!ink P (3*a+(t+1))).toNat := by
  unfold charge;rw [grow _ (by omega : 1≤t+1)]
  by_cases p : P (3*a+(t+1))
  · rw [bit0 (show ¬CrestPass.hole a P (t+1) from fun e=>e p),onB.mpr p];rfl
  rw [bit1 (show CrestPass.hole a P (t+1) from p),offB.mpr p];rfl

theorem read (l : 2≤b) (e : b%2=0) (q1 : ¬P (3*a+1)) (q2 : ¬P (3*a+2))
    (after : ∀ t, b<t → t≤3+2*n → ink P (3*a+t)=true)
    (even : ∀ t, b≤t → t≤3+2*n → charge a P t%2=0)
    (word : ∀ t, 1≤t → t≤3+2*n → joint a k P t=mark b t (ink P (3*a+t))) :
    CrestRead.inside (joint a k P) ⟨true,true,true⟩ n
      (stepAt b (3+2*n) (charge a P (3+2*n)))=1 := by
  induction n with
  | zero =>
    change CrestRead.inside _ _ 0 (stepAt b 3 (charge a P 3))=1
    have d : charge a P 2=1+1 := by
      unfold charge
      rw [grow _ (by omega),bit1 (show CrestPass.hole a P 2 from q2),
        grow _ (by omega),bit1 (show CrestPass.hole a P 1 from q1),pop0 (by intros;omega)]
    rw [CrestRead.inside,word 3 (by omega) (by omega),word 2 (by omega) (by omega),
      word 1 (by omega) (by omega),offB.mpr q1,offB.mpr q2,chargeStep a P 2,d]
    exact finish _ l e (fun h=>after _ h (by omega))
  | succ n ih =>
    rw [CrestRead.inside,word _ (by omega) (by omega),word _ (by omega) (by omega),
      show 3+2*(n+1)=3+2*n+2 by omega,chargeStep a P (3+2*n+1),chargeStep a P (3+2*n)]
    rw [step _ _ e (by omega) (fun h=>after _ h (by omega)) (fun h=>after _ h (by omega)) (by
      intro h;rw [← chargeStep,← chargeStep];exact even _ h (by omega))]
    exact ih (fun t h u=>after t h (by omega)) (fun t h u=>even t h (by omega))
      (fun t h u=>word t h (by omega))
#print axioms read
end Torch
end
end Screen.DuoPass.FanFifth
