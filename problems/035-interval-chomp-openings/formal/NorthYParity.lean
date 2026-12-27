import NorthYParityRun
namespace Screen.RowTwo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Board}
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000

theorem fullCount (a k m : Nat) (P : Board) (w : 3+2*m+3≤k) :
    let n:=3+2*m+3
    pop (CrestPass.hole a P) 2 (k+n+1)=
      pop (CrestPass.hole a P) (n+1) (k+1) + gap (joint a k P n) +
      gap (joint a k P (3+2*m+2)) + gap (joint a k P (3+2*m+1)) +
      CrestPass.remains a k P (3+2*m) := by
  dsimp only
  rw [grow _ (by omega),splitCount _ _ _ _ w]
  unfold gap
  rw [show space (joint a k P (3+2*m+3)).h =
    bit (CrestPass.hole a P) (k+(3+2*m+3)) by simp only [joint,Nat.add_assoc,spaceInk]]
  omega

theorem _root_.Screen.twoParity (sz : Coast.Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1)) (q2 : ¬P (3*a+2)) (t : ∀ z, P z → z≤4*a)
    (o : pop P (3*a+3) (4*a+1)%2=1)
    (few : pop (CrestPass.hole a P) (n+1) (k+1)≤2) : Loss a c off P := by
  have :=sz.sum;have :=sz.offset;have :=sz.odd;have :=sz.e;have :=sz.l;have :=sz.w
  have z : ink P (4*a)=true ↔ pop (CrestPass.hole a P) 2 (k+n+1)%2=0 := by
    have h:=countHoles (a:=a) P (by omega : 2≤k+n+1)
    rw [show 3*a+(k+n+1)=4*a by omega,
      Rim.popAdd P (j:=3*a+3) (by omega) (by omega)] at h
    rw [pop0 (l:=3*a+2) (r:=3*a+3) (by intro j u v; rwa [show j=3*a+2 by omega])] at h
    rw [grow _ (by omega)] at o
    rw [onB]
    by_cases p:P (4*a)
    · rw [bit1 p] at o;exact iff_of_true p (by omega)
    rw [bit0 p] at o;exact iff_of_false p (by omega)
  apply readBoard sz.toSize sz.e (by omega) f q0 t few
  intro m s h r u
  have f₁:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    enterOK _ r) _ (u (3+2*m+3) (by omega) (by omega))) _ (u (3+2*m+2) (by omega) (by omega))) _
      (u (3+2*m+1) (by omega) (by omega))
  apply closeRun m (of_decide_eq_true f₁) (fun _ l d=>u _ l (by omega)) q1 q2
  rw [z,←h,fullCount _ _ _ _ (by omega)]
  omega
#print axioms Screen.twoParity
end
end Screen.RowTwo
