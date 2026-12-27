import FinalShelfHeads
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000


theorem soloTrace (n : Nat) (r : Bool) (w : Bright a j P) (l : j≤3+2*n+3)
    (u : joint a k P (3+2*n+3)=lost (ink P (3*a+(3+2*n+3))))
    (v : joint a k P (3+2*n+2)=crown (ink P (3*a+(3+2*n+2))))
    (g : ∀ i, 1≤i → i≤3+2*n+1 → joint a k P i ∈ glyphs)
    (e : (lo a P (3+2*n+3)+hi a k P (3+2*n+3))%2=r.toNat) :
    CrestRead.inside (joint a k P) Profile.right n
      (header n (joint a k P) (if r then 16 else 7))=1 := by
  let x := ink P (3*a+(3+2*n+3))
  let y := ink P (3*a+(3+2*n+2))
  let z := joint a k P (3+2*n+1)
  let i := 3+2*n
  have h := beginSolo x y r (g (3+2*n+1) (by omega) (by omega)) _ _ e
  rw [header,u,v]
  apply or_self_iff.mp
  refine dualRun n soloTransitions soloTerminal w _ h (fun i l r => g i l (by omega)) ?_ ?_ ?_
  · change lo a P i%2=(lo a P (i+1+1+1)+space x+space y+space z.q)%2
    rw [loGrow a k,loGrow a k,loGrow a k,show i+1+1+1=3+2*n+3 by omega,
      show i+1+1=3+2*n+2 by omega,u,v]
    change lo a P i%2=(lo a P i+space z.q+space y+space x+space x+space y+space z.q)%2
    omega
  · change hi a k P i%2=(hi a k P (i+1+1+1)+space z.h)%2
    rw [hiGrow,hiGrow,hiGrow,show i+1+1+1=3+2*n+3 by omega,show i+1+1=3+2*n+2 by omega,u,v]
    change hi a k P i%2=(hi a k P i+space z.h+1+1+space z.h)%2
    omega
  intro b
  have := w.even
  change (z.q || (!y && x))=true
  by_cases d : j=3+2*n+1
  · have p : z.q=true := onB.mpr (d ▸ w.mem)
    simp only [p,Bool.true_or]
  have p : x=true := onB.mpr ((show j=3+2*n+3 by omega) ▸ w.mem)
  have m : y=false := offB.mpr (w.first _ (by omega) (by omega))
  simp only [p,m,Bool.not_false,Bool.and_self,Bool.or_true]

theorem insideEq (n s : Nat)
    (d : ∀ i, 1≤i → i≤3+2*n → joint a k Q i=joint a k P i) :
    CrestRead.inside (joint a k Q) Profile.right n s =
    CrestRead.inside (joint a k P) Profile.right n s := by
  induction n generalizing s with
  | zero =>
    rw [CrestRead.inside,CrestRead.inside,d _ (by omega) (by omega),
      d _ (by omega) (by omega),d _ (by omega) (by omega)]
  | succ n ih =>
    rw [CrestRead.inside,CrestRead.inside,d _ (by omega) (by omega),
      d _ (by omega) (by omega),ih _ (fun i l r => d i l (by omega))]

theorem dualTrace (n : Nat) (w : Bright a j P)
    (u : joint a k P (3+2*n+3)=lost true)
    (v : joint a k P (3+2*n+2)=lost true)
    (z : (joint a k P (3+2*n+1)).q=true)
    (g : ∀ i, 1≤i → i≤3+2*n+1 → joint a k P i ∈ glyphs)
    (b : lo a P (3+2*n+3)%2=0)
    (e : hi a k P (3+2*n+3)%2=0)
    (d : ∀ i, 1≤i → i≤3+2*n+1 → joint a k Q i=joint a k P i)
    (u' : joint a k Q (3+2*n+3)=lost true)
    (v' : joint a k Q (3+2*n+2)=Profile.solid) :
    CrestRead.inside (joint a k P) Profile.right n (header n (joint a k P) 16)=1 ∨
    CrestRead.inside (joint a k Q) Profile.right n (header n (joint a k Q) 16)=1 := by
  let i := 3+2*n
  let t := joint a k P (3+2*n+1)
  have h := beginDual (g (3+2*n+1) (by omega) (by omega)) z
  rw [header,header,u,v,u',v',d _ (by omega) (by omega),
    insideEq n _ (fun i l r => d i l (by omega))]
  refine dualRun n dualTransitions dualTerminal w _ h (fun i l r => g i l (by omega)) ?_ ?_ (fun _ => rfl)
  · rw [show 3+2*n+3=i+1+1+1 by omega,loGrow a k,loGrow a k,loGrow a k,
      show i+1+1+1=3+2*n+3 by omega,show i+1+1=3+2*n+2 by omega,u,v,z] at b
    change (lo a P i+0+0+0)%2=0 at b
    change lo a P i%2=0
    omega
  rw [show 3+2*n+3=i+1+1+1 by omega,hiGrow,hiGrow,hiGrow,
    show i+1+1+1=3+2*n+3 by omega,show i+1+1=3+2*n+2 by omega,u,v] at e
  change (hi a k P i+space t.h+1+1)%2=0 at e
  change hi a k P i%2=space t.h
  have : space t.h≤1 := by unfold space; cases t.h <;> decide
  omega

#print axioms soloTrace
#print axioms dualTrace

end UpperShelf
end
end Screen.DuoPass.FifthHigh
