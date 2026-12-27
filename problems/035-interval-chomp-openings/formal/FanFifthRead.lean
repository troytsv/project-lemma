import FanFifthCycle
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
theorem cycleRead (a k : Nat) (P : Board) (r s : Nat) (e : Bool)
    (f : ∀ j, 1≤j → j≤3+2*r → joint a k P j ∈ glyphs)
    (h : (s,(remains a k P (3+2*r)+(ink P (3*a+1)).toNat)%2) ∈ states e) :
    CrestRead.inside (joint a k P) ⟨true,true,e⟩ r s=1 := by
  induction r generalizing s with
  | zero =>
    rw [CrestRead.inside]
    have v : remains a k P 1 = space (joint a k P 1).h := by
      unfold remains
      rw [grow _ (by omega : k+1≤k+1),pop0 (by intro j u v;omega),pop0 (by intro j u v;omega)]
      simp only [joint,Nat.add_assoc,spaceInk,Nat.zero_add]
    have z:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (endCycle e) _ h) _ (f 3 (by omega) (by omega))) _ (f 2 (by omega) (by omega))) _ (f 1 (by omega) (by omega))
    rw [ite_eq_left ?_,decide_eq_true_eq] at z
    · exact z
    rw [follows _ _ _ (i:=2) (by omega),follows _ _ _ (i:=1) (by omega),v]
    simp only [Nat.reduceAdd,show (joint a k P 1).q=ink P (3*a+1) from rfl];omega
  | succ r ih =>
    rw [CrestRead.inside]
    apply ih _ (fun j l u=>f _ l (by omega))
    let j:=3+2*r
    have d : remains a k P (3+2*(r+1))=gap (joint a k P (j+2))+gap (joint a k P (j+1))+
        remains a k P j := by
      rw [show 3+2*(r+1)=j+1+1 by unfold j;omega,follows _ _ _ (i:=j+1) (by unfold j;omega),
        follows _ _ _ (i:=j) (by unfold j;omega),show j+1+1=j+2 from rfl];omega
    have z:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (runCycle e) _ h) _ (f (j+2) (by unfold j;omega) (by unfold j;omega))) _
        (f (j+1) (by unfold j;omega) (by unfold j;omega))
    rw [decide_eq_true_eq] at z
    rw [show ((remains a k P (3+2*(r+1)) + (ink P (3*a+1)).toNat)%2 +
        gap (joint a k P (j+2))+gap (joint a k P (j+1)))%2=
        (remains a k P j+(ink P (3*a+1)).toNat)%2 by omega] at z
    exact z

theorem cycleBoard (s : Bounds a c k m) (f : Room a c (3*a) P) (q0 : P (3*a))
    (b : ∀ z, P z → z≤4*a) (hn : ¬P (3*a+(k+m))) (hz : ¬P (3*a+(k+m-2)))
    (e : P (4*a) ↔ P (3*a+(k+m-1)))
    (few : pop (CrestPass.hole a P) (m+1) (k+1) ≤ 2)
    (d : (pop (CrestPass.hole a P) 2 (k+m-2)+(ink P (3*a+1)).toNat)%2=1) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine readBoard s.toSize s.e (by omega) f q0 b few ?_
  intro n r eq h g
  let j:=3+2*n
  have z : ink P (4*a)=(joint a k P (j+2)).h := by
    apply Bool.eq_iff_iff.mpr;change ink P (4*a)=true ↔ ink P (3*a+k+(j+2))=true
    rw [onB,onB,show 3*a+k+(j+2)=3*a+(k+m-1) by unfold j;omega];exact e
  rw [z]
  apply cycleRead _ _ _ _ _ _ (fun i v w=>g i v (by omega))
  have z₁ : (joint a k P (j+3)).h=false := by
    apply offB.mpr;rw [show 3*a+k+(j+3)=3*a+(k+m) by unfold j;omega];exact hn
  have z₂ : (joint a k P (j+1)).h=false := by
    apply offB.mpr;rw [show 3*a+k+(j+1)=3*a+(k+m-2) by unfold j;omega];exact hz
  have D : (pop (CrestPass.hole a P) (m+1) (k+1) + space (joint a k P (j+3)).q +
      space (joint a k P (j+2)).q + space (joint a k P (j+1)).q +
      remains a k P j + (ink P (3*a+1)).toNat)%2=1 := by
    have zz:=splitCount a k n P (by omega)
    simp only [eq] at zz
    rw [show k+m=k+m-2+1+1 by omega,grow _ (by omega : 2≤k+m-2+1),grow _ (by omega : 2≤k+m-2)] at zz
    simp only [gap,joint,spaceInk] at zz ⊢
    rw [show j+3=m by unfold j;omega]
    simp only [Nat.add_assoc (3*a) k] at zz
    rw [show k+(3+2*n+2)=k+m-2+1 by omega,show k+(3+2*n+1)=k+m-2 by omega] at zz
    simp only [spaceInk] at zz
    unfold j;omega
  have y:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    firstCycle _ h) _ (g (j+3) (by omega) (by unfold j;omega))) _
    (g (j+2) (by omega) (by unfold j;omega))) _ (g (j+1) (by omega) (by unfold j;omega))
  rw [ite_eq_left ⟨z₁,z₂⟩,decide_eq_true_eq] at y
  rw [show (1+pop (CrestPass.hole a P) (m+1) (k+1) + space (joint a k P (j+3)).q +
      space (joint a k P (j+2)).q + space (joint a k P (j+1)).q)%2=
      (remains a k P j+(ink P (3*a+1)).toNat)%2 by omega] at y
  exact y

#print axioms cycleBoard
end
end Screen.DuoPass.FanFifth
