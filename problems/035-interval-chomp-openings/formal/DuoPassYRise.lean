import DuoPassYExit
import NorthYProof
import CoastPassBasis
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000


open Screen.Coast

theorem center (s : Bounds a c k m) (p : Core a c m i P)
    (l : 2≤j) (u : j<k+m) (r : j≠i) (g : j≠m+1) :
    Loss a c off (duo a c P (3*a+j) (3*a+(m+1))) := by
  have := s.sum; have := s.w; have := s.offset; have := s.l
  have := p.low; have := p.high
  let R := duo a c P (3*a+j) (3*a+(m+1))
  have q (z) (v : z<a) : R (3*a+z) ↔ z≠1 ∧ z≠i ∧ z≠m+1 ∧ z≠j := by
    unfold R duo cut D; rw [p.q _ v]; omega
  have d : pop (CrestPass.hole a R) 2 (k+m)=3 := by
    refine countThree p.low (show i<m+1 by omega) (by omega) l u r g ?_
    intro z t b; unfold CrestPass.hole; rw [q _ (by omega)]; omega
  have h : R (4*a) := ⟨⟨p.top,by unfold D;omega⟩,by unfold D;omega⟩
  have t : R (3*a+k+m) := by rw [Nat.add_assoc]; exact (q _ (by omega)).mpr (by omega)
  refine settled (P:=R) s.toSize s.e (by omega) (kept s.toSize p.f (by omega) (by omega))
    ((q 0 (by omega)).mpr (by omega)) (mt (q _ (by omega)).mp (by omega))
    (fun _ v => p.stop _ v.1.1) (iff_of_true h t) (by rw [d]; decide)
    (maxTwo (i:=j) (j:=m+1) ?_) (Or.inl (witness (x:=m+1) (by omega) (by omega) ?_))
  · intro z a b y; unfold CrestPass.hole at y; rw [q _ (by omega)] at y; omega
  unfold CrestPass.hole; rw [q _ (by omega)]; omega

theorem rise (s : Bounds a c k m) (p : Core a c m i P)
    (w : DuoPass.inside (4*a+k+i+1) (5*a) Q) (e : pop Q (4*a+k+i+1) (5*a)%2=0) :
    Loss a c off (augment P Q) := by
  have := s.sum; have := s.w; have := s.offset; have := s.l
  have := p.low; have := p.high
  have f := p.loss s.toSize s.e s.w
  by_cases u : i≤m-2
  case neg =>
    have g : augment P Q=P := by
      funext x; apply propext
      refine ⟨fun z => z.elim id ?_, Or.inl⟩
      intro z
      obtain ⟨l,r⟩:=w _ z
      obtain ⟨y,v,t,_,ne⟩:=popOther l r z e
      omega
    rwa [g]
  refine positive (fun y v => by have := p.stop _ v; omega) (by omega) w e f ?_
  rintro x v ⟨z,l,r,g⟩
  have := p.stop _ v
  unfold D at g
  by_cases b : x<3*a
  · obtain ⟨t,rfl⟩ : ∃ t, x=2*a+k+t := ⟨x-(2*a+k), by omega⟩
    exact north s.toSize s.e s.w _ _ p t (by omega) (by omega)
  by_cases d : x=3*a
  · subst x
    have f' : Room a c (3*a+1) P := by
      refine ⟨p.f.toReady,?_⟩
      intro y b t
      by_cases j : y=3*a
      · rw [j]; exact v
      exact p.f.haveAt _ b (by omega)
    have h := CoastPass.zero s.toSize s.e f' (by omega)
    exact ⟨_,h.2.1,fun _ _ _ => Or.inr (by unfold D;omega),h.2.2⟩
  by_cases c' : x=4*a ∨ x=3*a+k+m
  · refine ⟨aim a k m i,⟨?_,?_⟩,?_,exit s.toSize s.e s.w s.l p u c'⟩
    · unfold aim; apply (p.q _ (by split <;> omega)).mpr; split <;> omega
    · unfold D aim; split <;> omega
    intro y hl hr; unfold D aim; split <;> omega
  obtain ⟨j,rfl⟩ : ∃ j, x=3*a+j := ⟨x-3*a,by omega⟩
  obtain ⟨r1,r2⟩ := (p.q _ (by omega)).mp v
  exact ⟨3*a+(m+1),⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    fun _ _ _ => Or.inr (by unfold D;omega),center s p (by omega) (by omega) r2 (by omega)⟩

#print axioms rise

end
end Screen.DuoPass.Y

