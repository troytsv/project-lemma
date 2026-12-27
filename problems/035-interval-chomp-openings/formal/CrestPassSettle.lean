import CrestPassCount
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

theorem splitCount (a k m : Nat) (P : Pos) (w : 3+2*m+3≤k) :
    let n := 3+2*m+3
    pop (hole a P) 2 (k+n) =
      pop (hole a P) (n+1) (k+1) + space (joint a k P n).q +
      gap (joint a k P (3+2*m+2)) + gap (joint a k P (3+2*m+1)) +
      remains a k P (3+2*m) := by
  let i := 3+2*m
  change pop (hole a P) 2 (k+(i+3)) = _
  rw [Rim.popAdd _ (j:=k+1) (by omega) (by omega),
      Rim.popAdd _ (j:=i+3+1) (by omega) (by omega : i+3+1≤k+1),
      grow _ (by omega : 2≤i+3),Nat.add_assoc k i 3 |>.symm]
  have h : remains a k P (i+1+1) =
      remains a k P i + gap (joint a k P (i+1)) + gap (joint a k P (i+1+1)) := by
    rw [follows _ _ _ (by omega),follows _ _ _ (by omega)]
  unfold remains at h ⊢
  rw [show i+1+1=i+2 by omega, ←Nat.add_assoc k i 2,show k+i+2+1=k+i+3 by omega,show i+2+1=i+3 by omega] at h
  simp only [joint,spaceInk] at h ⊢
  unfold i at *
  omega

theorem readBoard (sz : Size a c k n) (ev : n%2=0) (w : n+3≤k)
    (f : Room a c (3*a) P) (q0 : P (3*a)) (cap : ∀ y, P y → y≤4*a)
    (few : pop (hole a P) (n+1) (k+1) ≤ 2)
    (go : ∀ m s, 3+2*m+3=n → (s,pop (hole a P) (n+1) (k+1)) ∈ rim →
      (∀ j, 1≤j → j≤n → joint a k P j ∈ glyphs) →
      inside (joint a k P) ⟨true,true,ink P (4*a)⟩ m (header m (joint a k P) s)=1) :
    Loss a c off P := by
  have :=sz.sum; have :=sz.offset; have :=sz.big; have :=sz.odd
  obtain ⟨r,eq⟩ : ∃ r, n+(1+2*r)=k := ⟨(k-n)/2,by omega⟩
  obtain ⟨m,e⟩ : ∃ m, 3+2*m+3=n := ⟨(n-6)/2,by omega⟩
  have g : ∀ j, 1≤j → j≤n → joint a k P j ∈ glyphs := by
    intro j l u
    unfold joint
    rw [onB.mpr (f.haveAt (2*a+j) (by omega) (by omega)),
      onB.mpr (f.haveAt (2*a+k+j) (by omega) (by omega))]
    cases ink P (3*a+j) <;> cases ink P (3*a+k+j) <;> decide
  have z : (outside n (slot a P) r 3,pop (hole a P) (n+1) (k+1)) ∈ rim := by
    rw [←eq] at few
    rw [←eq,←Nat.zero_add (pop _ _ _)]
    refine runOut r (.head _) (by omega) ?_ (by omega)
    intro j l u
    unfold slot
    rw [onB.mpr (f.haveAt (2*a+j) (by omega) (by omega))]
    cases ink P (3*a+j) <;> decide
  refine (lowerBoard sz (CrestWord.certify eq e) f.toReady cap).mp ?_
  rw [calculate,tip,onB.mpr (f.haveAt (2*a) (by omega) (by omega)),onB.mpr q0]
  exact go m _ e z g

theorem settled (sz : Size a c k n) (ev : n%2=0) (w : n+3≤k) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : ¬P (3*a+1)) (cap : ∀ y, P y → y≤4*a)
    (same : P (4*a) ↔ P (3*a+k+n))
    (d : pop (hole a P) 2 (k+n) ∈ ([1,3] : List Nat))
    (few : pop (hole a P) (n+1) (k+1) ≤ 2)
    (hit : pop (hole a P) (n+1) (k+1) ≠ 0 ∨ hole a P (n-1)) :
    Loss a c off P := by
  have :=sz.sum; have :=sz.offset; have :=sz.big; have :=sz.odd
  refine readBoard sz ev w f q0 cap few ?_
  intro m s e z g
  have tipEq : ink P (4*a)=(joint a k P n).h := by
    cases e : ink P (4*a)
    · exact (offB.mpr (mt same.mpr (offB.mp e))).symm
    · exact (onB.mpr (same.mp (onB.mp e))).symm
  rw [tipEq,←e,header]
  rw [←e] at z hit d
  rw [splitCount _ _ _ _ (by omega)] at d
  apply runIn m (fun j l u=>g j l (by omega)) q1
  apply firstCheck z (g _ (by omega) (by omega)) (g _ (by omega) (by omega))
    (g _ (by omega) (by omega)) d
  exact hit.imp_right fun h=>offB.mpr h

#print axioms settled
end
end Current.Wide.Arch.CrestPass
