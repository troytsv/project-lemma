import DuoPassJCore
import CoastPassXOdd
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

theorem Frame.same (s : Bounds a c k m) (t : Frame a k m j P) : P (4*a) ↔ P (3*a+k+m) := by
  have :=s.l;have :=s.sum;have :=s.offset
  rw [show 4*a=3*a+k+m+1 by omega]
  exact (t.hi m (by omega) (by omega) s.e).symm

theorem Frame.parity (s : Bounds a c k m) (t : Frame a k m j P) :
    pop (CrestPass.hole a P) 2 (a+1)%2=1 := by
  have :=s.l;have :=s.e;have :=s.odd;have :=s.sum;have :=s.offset;have :=s.w
  have :=t.lower;have :=t.upper;have :=t.odd
  let H := CrestPass.hole a P
  have l := pairedCount H 3 ((j-3)/2) (by
    intro i b;unfold H CrestPass.hole;rw [←Nat.add_assoc (3*a) _ 1]
    exact not_congr (t.lo _ (by omega) (by omega) (by omega) (by omega)))
  have r := pairedCount H (j+2) ((m-j-1)/2) (by
    intro i b;unfold H CrestPass.hole;rw [←Nat.add_assoc (3*a) _ 1]
    exact not_congr (t.lo _ (by omega) (by omega) (by omega) (by omega)))
  have h := pairedCount H (k+4) ((m-2)/2) (by
    intro i b;unfold H CrestPass.hole;rw [←Nat.add_assoc (3*a) _ 1,show k+4+2*i=k+(4+2*i) by omega,←Nat.add_assoc (3*a) k]
    exact not_congr (t.hi _ (by omega) (by omega) (by omega)))
  rw [show 3+2*((j-3)/2)=j by omega] at l
  rw [show j+2+2*((m-j-1)/2)=m+1 by omega] at r
  rw [show k+4+2*((m-2)/2)=a+1 by omega] at h
  have m0 : pop H (m+1) (k+4)=0 := pop0 (fun z u v p=>p (t.mid z (by omega) (by omega)))
  have b : pop H 2 3=0 := by
    apply pop0;intro i l u d;rw [show i=2 by omega] at d;exact d t.q2
  have w : pop H j (j+2)=1 := by
    apply popSingle (x:=j) (by omega) (by omega) t.miss
    intro z l u p
    by_cases z' : z=j+1
    · subst z;exact False.elim (p t.nextP)
    omega
  change pop H 2 (a+1)%2=1
  rw [Gap.add H (j:=3) (by omega) (by omega),Gap.add H (l:=3) (j:=j) (by omega) (by omega),
    Gap.add H (l:=j) (j:=j+2) (by omega) (by omega),Gap.add H (l:=j+2) (j:=m+1) (by omega) (by omega),
    Gap.add H (l:=m+1) (j:=k+4) (by omega) (by omega)]
  omega

theorem dropTwo {x y : Nat} (p : W (3*a+x)) (q : W (3*a+y)) (u : 2≤x)
    (v : x≤a) (h : 2≤y) (g : y≤a) (d : x≠y)
    (b : ∀ z, 2≤z → z≤a → (P (3*a+z) ↔ W (3*a+z) ∧ z≠x ∧ z≠y)) :
    pop (CrestPass.hole a P) 2 (a+1)=pop (CrestPass.hole a W) 2 (a+1)+2 := by
  let T := fun z=>CrestPass.hole a P z ∧ z≠x
  have tx : CrestPass.hole a P x := by unfold CrestPass.hole;rw [b _ u v];simp
  have ty : T y := by unfold T CrestPass.hole;rw [b _ h g];simp [Ne.symm d]
  have e := popDrop (Q:=T) (r:=a+1) u (by omega) tx (fun _ _ _=>Iff.rfl)
  have k := popDrop (Q:=CrestPass.hole a W) (r:=a+1) h (by omega) ty (by
    intro z l u;unfold T CrestPass.hole;rw [b _ l (by omega)]
    by_cases a' : z=x
    · subst z;simp [p]
    by_cases b' : z=y
    · subst z;simp [q]
    simp [a',b'])
  omega

theorem leftOne (d : pop (CrestPass.hole a P) 2 (a+1)%2=1) (p : P (3*a+1)) :
    pop (CrestPass.hole a P) 1 (a+1)%2=1 := by
  have e : 2≤a+1 := by
    by_cases w : 2≤a+1
    · exact w
    rw [pop0 (by intro z l u;omega)] at d;omega
  rw [Gap.add _ (j:=2) (by omega) e,pop0 (l:=1) (by
    intro z l u h;rw [show z=1 by omega] at h;exact h p)]
  omega

theorem leftZero (d : pop (CrestPass.hole a P) 2 (a+1)%2=1) (p : ¬P (3*a+1)) :
    pop (CrestPass.hole a P) 1 (a+1)%2=0 := by
  have e : 2≤a+1 := by
    by_cases w : 2≤a+1
    · exact w
    rw [pop0 (by intro z l u;omega)] at d;omega
  rw [Gap.add _ (j:=2) (by omega) e,popSingle (l:=1) (r:=2) (x:=1) (by omega) (by omega)
    (show CrestPass.hole a P 1 from p) (by intro z l u h;omega)]
  omega
#print axioms Frame.parity

end
end Screen.DuoPass.Y.Jump

