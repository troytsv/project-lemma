import ZeroPassBendLow
import DuoPassYPairsCount
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Shade
open ZeroRead
open ZeroRead.Spur
open Bend
structure Prefix (a i : Nat) (P : Board) : Prop where
  il : 4≤i
  ie : i%2=0
  tip : P (3*a+i)
  pair : ∀ t, 2≤t → t<i → t%2=0 → (P (3*a+t) ↔ P (3*a+(t+1)))

theorem Prefix.even (p:Prefix a i P): cost P a i%2=0:=by
  have :=p.il;have :=p.ie
  have e:=Y.pairedCount (CrestPass.hole a P) 4 ((i-4)/2)
    (fun j l=>not_congr (p.pair _ (by omega) (by omega) (by omega)))
  rw [show 4+2*((i-4)/2)=i by omega] at e
  unfold cost;rw [grow _ (by omega),bit0 (fun t=>t p.tip)]
  omega

theorem pivot (p:Prefix a i P) (v:(t,cost P a (i+1)%2) ∈ Bend.orbit) :
    stride (atJ P a (i+1)) (atJ P a i) t=182:=by
  have :=p.il
  have :=p.even;unfold cost at this
  rw [cost,grow _ (by omega)] at v
  unfold atJ
  rw [onB.mpr p.tip]
  by_cases g:P (3*a+(i+1))
  · rw [onB.mpr g]
    rw [bit0 (show ¬CrestPass.hole a P (i+1) from fun t=>t g),
      show (pop (CrestPass.hole a P) 4 (i+1)+0)%2=0 by omega] at v
    simp [Bend.orbit] at v
    rcases v with rfl|rfl <;> decide +kernel
  rw [offB.mpr g]
  rw [bit1 (show CrestPass.hole a P (i+1) from g),
    show (pop (CrestPass.hole a P) 4 (i+1)+1)%2=1 by omega] at v
  simp [Bend.orbit] at v
  rcases v with rfl|rfl <;> decide +kernel

theorem double (p:Prefix a i P) (l:2≤j) (u:j<i) (e:j%2=0):
    ink P (3*a+(j+1)) = ink P (3*a+j):=by
  apply Bool.eq_iff_iff.mpr;rw [onB,onB,p.pair _ l u e]

theorem insideLow (n:Nat) (p:Prefix a i P)
    (one:joint a k R 1=Profile.pair)
    (base:∀ j,2≤j → j≤3+2*n → joint a k R j=atJ P a j)
    (v:3+2*n<i → t=182)
    (h:i≤3+2*n → (t,cost P a (3+2*n)%2) ∈ Bend.orbit):
    CrestRead.inside (joint a k R) Profile.right n t=1:=by
  have :=p.il;have :=p.ie
  induction n generalizing t with
  | zero =>
    rw [CrestRead.inside,one,base _ (by omega) (by omega),base _ (by omega) (by omega),v (by omega)]
    unfold atJ
    rw [show 3=2+1 by omega,double p (by omega) (by omega) (by omega)]
    cases ink P (3*a+2) <;> decide +kernel
  | succ n ih =>
    rw [CrestRead.inside,base _ (by omega) (by omega),base _ (by omega) (by omega)]
    refine ih (fun j l r=>base _ l (by omega)) ?_ (fun r=>pairStep (3+2*n) (by omega) (h (by omega)))
    intro r
    by_cases e:i=3+2*n+1
    · subst i;exact pivot p (h (by omega))
    rw [v (by omega),show 3+2*n+2=3+2*n+1+1 by omega]
    unfold atJ
    rw [double p (by omega) (by omega) (by omega)]
    cases ink P (3*a+(3+2*n+1)) <;> decide +kernel
#print axioms insideLow
end Shade
end
end Screen.DuoPass.Film
