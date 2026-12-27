import CoastPassLedgeRead
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Ledge
open Narrow Strand


theorem stop (s:Bounds a c k n) (f:Room a c (3*a) P)
    (q0:P (3*a)) (q:¬P (3*a+1)) (cap:∀ z,P z → z≤4*a)
    (mid:∀ j,n<j → j<k+n → P (3*a+j)) (last:¬P (3*a+n))
    (endp:P (4*a) ↔ ¬P (3*a+(k+n)))
    (l:3≤i) (u:i<n) (o:i%2=1)
    (pair:∀ j,3≤j → j<n-1 → start i j → (P (3*a+j) ↔ P (3*a+(j+1))))
    (shape:(¬P (3*a+2) ∧ P (3*a+i)) ∨
      (P (3*a+2) ∧ i=n-1 ∧ ¬P (3*a+i) ∧ P (3*a+(n-2)) ∧ P (4*a))) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have cm:pop (CrestPass.hole a P) (n+1) (k+1)=0 :=by
    exact pop0 (fun z l u p=> p (mid _ l (by omega)))
  refine readBoard s.toSize s.e (by omega) f q0 cap (by omega) ?_
  intro r b eq h _
  rw [cm] at h
  simp [rim] at h
  subst b
  have w (i) (l:1≤i) (u:i≤n) :
      joint a k P i=⟨ink P (3*a+i),true,ink P (3*a+(k+i)),true⟩ := by
    rw [joint,onB.mpr (f.haveAt (2*a+i) (by omega) (by omega)),onB.mpr (f.haveAt (2*a+k+i) (by omega) (by omega)),
      Nat.add_assoc]
  have ct (i) (l:1≤i) (u:i<n) : joint a k P i = chip (ink P (3*a+i)) := by
    rw [w _ l (by omega),onB.mpr (mid (k+i) (by omega) (by omega))];rfl
  have e (j) (l:3≤j) (u:j<n-1) (o:start i j) : ink P (3*a+j) = ink P (3*a+(j+1)) := by
    unfold ink;rw [propext (pair _ l u o)]
  have z : ink P (3*a+(k+n)) = !(ink P (4*a)) := by
    by_cases m:P (4*a)
    · rw [onB.mpr m,offB.mpr (endp.mp m)];rfl
    rw [offB.mpr m,onB.mpr (Classical.byContradiction (mt endp.mpr m))];rfl
  have q₁ : joint a k P 1=behindH := by rw [ct _ (by omega) (by omega),offB.mpr q];rfl
  rcases shape with ⟨q₂,pin⟩|⟨q₂,ei,gone,near,live⟩
  · apply left _ (fun j=>ink P (3*a+j)) _ l o (onB.mpr pin) q₁ _ r
    · exact fun j l u=>ct j (by omega) (by omega)
    · exact fun j l u=>e j l (by omega)
    · rw [header,eq,w _ (by omega) (by omega),ct _ (by omega) (by omega),ct _ (by omega) (by omega),z,offB.mpr last]
      split
      · rw [←e (3+2*r+1) (by omega) (by omega) (.inr (by omega))]
        cases ink P (4*a) <;> cases ink P (3*a+(3+2*r+1)) <;> decide +kernel
      rw [show 3+2*r+2=i by omega,onB.mpr pin,←e (3+2*r) (by omega) (by omega) (.inl (by omega))]
      cases ink P (4*a) <;> cases ink P (3*a+(3+2*r)) <;> decide +kernel
    rw [ct _ (by omega) (by omega),offB.mpr q₂];rfl
  rw [onB.mpr live]
  refine tip _ (fun j=>ink P (3*a+j)) q₁ ?_ r _ (fun j l u=>ct _ (by omega) (by omega))
    (fun j l u o=>e _ l (by omega) (.inl (by omega))) ?_
  · rw [ct _ (by omega) (by omega),onB.mpr q₂];rfl
  rw [header,eq,w _ (by omega) (by omega),ct _ (by omega) (by omega),ct _ (by omega) (by omega),z,offB.mpr last,
    onB.mpr live,show 3+2*r+2=i by omega,offB.mpr gone,show 3+2*r+1=n-2 by omega,onB.mpr near,
    e (3+2*r) (by omega) (by omega) (.inl (by omega)),show 3+2*r+1=n-2 by omega,onB.mpr near]
  decide +kernel
#print axioms stop
end Ledge
end
end Screen.Coast
