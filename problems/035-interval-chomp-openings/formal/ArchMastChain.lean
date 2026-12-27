import ArchMastSlot
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Mast
open Profile CapeRead Relay Cape Bank Beam
set_option maxHeartbeats 1900000
theorem finish (s : Size a c k n) (p : Plank a c k n j P)
    (b : Holds mt4 (record a k j P 4 t)) :
    doneAt (joint a k P 3) (joint a k P 2) (joint a k P 1) (tip a P) t=1 := by
  have :=s.offset;have :=s.sum;have :=s.wide;have :=s.big;have :=p.l;have :=p.r
  have e:=step m7 s p (i:=3) (by omega) (by omega) b
  have h:=step m8 s p (i:=2) (by omega) (by omega) e
  let z:=j8 (j7 t (joint a k P 3)) (joint a k P 2)
  have w : (record a k j P 2 z).seen=true := by simp [record,p.l]
  have y : ( (record a k j P 2 z).bit ^^ ink P (3*a+1))=ink P (3*a) := by
    have q:=p.low
    have v:=p.high
    rw [popFront P (by omega : 3*a<3*a+k+1),popFront P (by omega : 3*a+1<3*a+k+1),
      show 3*a+1+1=3*a+2 by omega,←inkNat,←inkNat] at q
    rw [popFront P (by omega : 3*a+k+1<4*a),bit0 (p.erased s (by omega) (by omega)),
      show 3*a+k+1+1=3*a+k+2 by omega] at v
    change (odd (pop P (3*a+2) (3*a+k+1)+pop P (3*a+k+2) (4*a)) ^^ ink P (3*a+1))=_
    rw [← bitParity]
    cases a₀:ink P (3*a) <;>unfold odd <;>simp [a₀] at q ⊢ <;>omega
  have k₀:ink P (3*a)=true → ink P (3*a+1)=true:=fun v=>inkOn.mpr (p.linked (inkOn.mp v))
  have u:tip a P=midTip (ink P (3*a)) := by
    unfold tip midTip
    rw [onB.mpr ((p.drow (2*a) (by omega) (by omega)).mpr (by omega)),
      offB.mpr (show ¬P (4*a) by intro e;have :=p.cap _ e;omega)]
  have v:joint a k P 1=stem (ink P (3*a+1)) := by
    unfold joint stem
    rw [onB.mpr ((p.drow (2*a+1) (by omega) (by omega)).mpr (by omega)),
      offB.mpr (p.erased s (x:=3*a+k+1) (by omega) (by omega)),
      onB.mpr ((p.drow (2*a+k+1) (by omega) (by omega)).mpr (by omega))]
  rw [u,v]
  exact last4 _ h w _ _ y k₀

theorem mid (s : Size a c k n) (p : Plank a c k n j P)
    (u : 3+2*m≤n) (b : Holds mt4 (record a k j P (3+2*m+1) t)) :
    inside (joint a k P) (tip a P) m t=1 := by
  have :=s.big;have :=s.wide
  induction m generalizing t with
  | zero => exact finish s p b
  | succ m ih =>
    rw [show 3+2*(m+1)+1=3+2*m+2+1 by omega] at b
    have v:=step m5 s p (by omega) (by omega) b
    have w:=step m6 s p (i:=3+2*m+1) (by omega) (by omega) v
    rw [inside]
    exact ih (by omega) w

theorem Plank.loss (s : Size a c k n) (v : Portable a c k n) (p : Plank a c k n j P) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=p.r
  refine v p.toReady (by intro i l;exact Nat.le_of_lt (p.cap _ l)) ?_
  intro r m f u
  have b:Holds mt0 (record a k j P (3+2*m+4+1) 3) := by
    rw [u]
    have w:decide (n+1≤j)=false := by simp;omega
    unfold record
    rw [pop0 (P:=P) (l:=3*a+(n+1)) (r:=3*a+k+1)
      (by intro i l r;exact p.erased s (by omega) (by omega)),
      pop0 (P:=P) (l:=3*a+k+(n+1)) (r:=4*a) (by intros;omega),w]
    unfold Holds
    decide +kernel
  have x:=step m1 s p (by omega) (by omega) b
  have y:=step m2 s p (i:=3+2*m+3) (by omega) (by omega) x
  have z:=step m3 s p (i:=3+2*m+2) (by omega) (by omega) y
  have h:=step m4 s p (i:=3+2*m+1) (by omega) (by omega) z
  rw [Quay.blankEnd r (fun i l q=>p.endSlots s l (by omega))]
  exact mid s p (by omega) h
#print axioms Plank.loss
end Mast
end
end Current.Wide.Arch

