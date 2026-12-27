import DuoPassYPath
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000


namespace Cycle

open Screen.Coast

theorem decode (s : Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : ¬P (3*a+1)) (q2 : ¬P (3*a+2))
    (t : ∀ z, P z → z≤4*a) (e : ∀ j, 1≤j → j≤3 → P (3*a+k+j))
    (b : Nat) (c' : b≤1) (count : pop (CrestPass.hole a P) (m+1) (k+1)=b)
    (d : Nat → Nat)
    (start : head (ink P (4*a)) (ink P (3*a+m)) (ink P (3*a+(m-1)))
      (ink P (3*a+k+(m-1))) (ink P (3*a+k+(m-2))) (ink P (3*a+k+m)) b (d (m-3)))
    (run : ∀ j, 3≤j → j≤m-3 → j%2=1 →
      path (ink P (3*a+(j+1))) (ink P (3*a+j)) (ink P (3*a+k+j))
        (ink P (3*a+k+(j-1))) (d j) (d (j-2))) (done : d 1=0) :
    Loss a c off P := by
  have := s.w; have := s.sum; have := s.offset; have := s.l
  refine readBoard s.toSize s.e (by omega) f q0 t (by omega) ?_
  intro n a' eq r g
  rw [count] at r
  have st : (a',b) ∈ starts := by
    simp [starts]; simp [rim] at r; omega
  let J := joint a k P
  have top : (⟨header n J a',ink P (4*a),(J (3+2*n+1)).q,d (3+2*n)⟩:Stamp) ∈ bank := by
    rw [header,eq, show 3+2*n+2=m-1 by omega,show 3+2*n+1=m-2 by omega,
      show 3+2*n=m-3 by omega]
    exact beginRun st (g _ (by omega) (by omega)) (g _ (by omega) (by omega))
      (g _ (by omega) (by omega)) start
  suffices ∀ r, r≤n → ∀ y, (⟨y,ink P (4*a),(J (3+2*r+1)).q,d (3+2*r)⟩:Stamp) ∈ bank →
      CrestRead.inside J ⟨true,true,ink P (4*a)⟩ r y = 1 from this n (by omega) _ top
  intro l
  induction l with
  | succ l ih =>
    intro v y z
    rw [CrestRead.inside]
    apply ih (by omega)
    have u := go (d (3+2*l)) z (g (3+2*l+2) (by omega) (by omega))
      (g (3+2*l+1) (by omega) (by omega))
    apply u
    have p := run (3+2*l+2) (by omega) (by omega) (by omega)
    rw [show 3+2*l+2-2=3+2*l by omega, show 3+2*l+2-1=3+2*l+1 by omega] at p
    exact p
  | zero =>
    intro v y z
    let u : Stamp := ⟨y,ink P (4*a),ink P (3*a+4),d 3⟩
    have l : ink P (3*a+3) ∈ bits := by cases ink P (3*a+3) <;> decide
    have h := List.all_eq_true.mp (List.all_eq_true.mp finish u z) _ l
    have r := run 3 (by omega) (by omega) (by omega)
    change path u.prev _ _ _ u.debt (d 1) at r
    rw [onB.mpr (e 3 (by omega) (by omega)),onB.mpr (e (3-1) (by omega) (by omega)),done] at r
    have z' : (cost u.prev (ink P (3*a+3))==u.debt ||
        (u.debt==2 && u.prev && !ink P (3*a+3))) = true := by
      rcases r with ⟨_,⟨_,h'⟩|⟨_,d',_⟩⟩|⟨_,d',_⟩|⟨b,_,p,q,_⟩
      · simp [h',cost]
      · omega
      · omega
      simp [b,p,q]
    rw [ite_eq_left z'] at h
    have j (x) (p : 1≤x) (l : x≤3) :
        J x=⟨ink P (3*a+x),true,true,true⟩ := by
      unfold J joint; rw [onB.mpr (e _ p l),onB.mpr (f.haveAt (2*a+x) (by omega) (by omega)),
        onB.mpr (f.haveAt (2*a+k+x) (by omega) (by omega))]
    rw [CrestRead.inside,j _ (by omega) (by omega),j _ (by omega) (by omega),j _ (by omega) (by omega),
      offB.mpr q1,offB.mpr q2]
    exact of_decide_eq_true h
#print axioms decode
end Cycle

end
end Screen.DuoPass.Y

