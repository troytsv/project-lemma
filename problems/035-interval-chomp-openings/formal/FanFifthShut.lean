import FanFifthHead
namespace Screen.DuoPass.FanFifth
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Current.Wide.Arch.CrestPass Coast
set_option maxHeartbeats 1200000
theorem centerOff (s : Bounds a c k m) (p : Y.Core a c m i P)
    (l : 2≤j) (u : j<k+m) (r : j≠i) (g : j≠m+1) :
    Loss a c off (duo a c (shut a c k m P) (3*a+j) (3*a+(m+1))) := by
  have := s.sum; have := s.w; have := s.offset; have := s.l
  have := p.low; have := p.high
  let R := duo a c (shut a c k m P) (3*a+j) (3*a+(m+1))
  have q (z) (v : z<a) : R (3*a+z) ↔ z≠1 ∧ z≠i ∧ z≠m+1 ∧ z≠j ∧ z≠k+m := by
    unfold R shut duo cut D; rw [p.q _ v]; omega
  have d : pop (CrestPass.hole a R) 2 (k+m)=3 := by
    refine countThree p.low (show i<m+1 by omega) (by omega) l u r g ?_
    intro z t b; unfold CrestPass.hole; rw [q _ (by omega)]; omega
  have h : ¬R (4*a) := fun g=>g.1.1.2 (.inl rfl)
  have t : ¬R (3*a+k+m) := by rw [Nat.add_assoc,q _ (by omega)];omega
  refine settled (P:=R) s.toSize s.e (by omega) (kept s.toSize (kept s.toSize p.f (by omega) (by omega)) (by omega) (by omega))
    ((q 0 (by omega)).mpr (by omega)) (mt (q _ (by omega)).mp (by omega))
    (fun _ v => p.stop _ v.1.1.1.1) (iff_of_false h t) (by rw [d]; decide)
    (maxTwo (i:=j) (j:=m+1) ?_) (Or.inl (witness (x:=m+1) (by omega) (by omega) ?_))
  · intro z a b y; unfold CrestPass.hole at y; rw [q _ (by omega)] at y; omega
  unfold CrestPass.hole; rw [q _ (by omega)]; omega


theorem riseOff (s : Bounds a c k m) (p : Y.Core a c m i P)
    (w : inside (4*a+k+i+1) (5*a) Q) (e : pop Q (4*a+k+i+1) (5*a)%2=0) :
    Loss a c off (augment (shut a c k m P) Q) := by
  have := s.sum;have := s.w;have := s.offset;have := s.l;have :=p.low;have :=p.high
  let R := shut a c k m P
  have b (x) (f : R x) : x<3*a+k+m := by
    have := p.stop _ f.1.1
    have j := f.1.2;have l :=f.2;unfold D at j l;omega
  refine positive (fun y v => by have := b _ v;omega) (by omega) w e
    (closed s.toSize s.e s.w p) ?_
  rintro x v ⟨z,l,r,g⟩
  have := b _ v
  unfold D at g
  by_cases lt : x<3*a
  · obtain ⟨t,rfl⟩ : ∃ t, x=2*a+k+t := ⟨x-(2*a+k),by omega⟩
    have d : cut a c (shut a c k m P) (2*a+k+t)=cut a c P (2*a+k+t) := by
      funext j; apply propext
      refine ⟨fun a=>⟨a.1.1.1,a.2⟩,?_⟩
      rintro ⟨v,x⟩;have :=p.stop _ v;unfold D at x
      exact ⟨⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩,by unfold D;omega⟩
    unfold duo;rw [d]
    exact Y.north s.toSize s.e s.w _ _ p t (by omega) (by omega)
  by_cases d : x=3*a
  · subst x
    have f : Room a c (3*a) R := kept s.toSize p.f (by omega) (by omega)
    have f' : Room a c (3*a+1) R := by
      refine ⟨f.toReady,?_⟩
      intro y b t
      by_cases j : y=3*a
      · rw [j]; exact v
      exact f.haveAt _ b (by omega)
    have h := CoastPass.zero s.toSize s.e f' (by omega)
    exact ⟨_,h.2.1,fun _ _ _ => Or.inr (by unfold D;omega),h.2.2⟩
  obtain ⟨j,rfl⟩ : ∃ j, x=3*a+j := ⟨x-3*a,by omega⟩
  obtain ⟨r1,r2⟩ := (p.q j (by omega)).mp v.1.1
  exact ⟨3*a+(m+1),⟨⟨⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    by unfold D;omega⟩,by unfold D;omega⟩,
    fun _ _ _ => Or.inr (by unfold D;omega),centerOff s p (by omega) (by omega) r2 (by omega)⟩

#print axioms riseOff
end
end Screen.DuoPass.FanFifth
