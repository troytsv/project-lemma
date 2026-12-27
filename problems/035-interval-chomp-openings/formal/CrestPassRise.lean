import DuoPassYRise
import CoastPassParity
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

theorem risePlus (s : Bounds a c k m) (p : Core a c m i P)
    (w : DuoPass.inside (4*a+k+i+1) (5*a+1) Q) (e : pop Q (4*a+k+i+1) (5*a+1)%2=0) :
    Loss a c off (augment P Q) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.low;have :=p.high
  refine positive (fun y v => by have := p.stop _ v; omega) (by omega) w e
    (p.loss s.toSize s.e s.w) ?_
  rintro x v ⟨z,l,r,g⟩
  have := p.stop _ v
  unfold D at g
  by_cases b : x<3*a
  · obtain ⟨t,rfl⟩ : ∃ t, x=2*a+k+t := ⟨x-(2*a+k), by omega⟩
    obtain ⟨y,q,d,h⟩:=north s.toSize s.e s.w _ _ p t (by omega) (by omega)
    refine ⟨y,q,?_,h⟩
    intro u l v;by_cases b:u=5*a
    · exact .inl (by unfold D;omega)
    exact d u l (by omega)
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
  · by_cases u:i≤m-2
    · refine ⟨aim a k m i,⟨?_,?_⟩,?_,exit s.toSize s.e s.w s.l p u c'⟩
      · unfold aim; apply (p.q _ (by split <;> omega)).mpr; split <;> omega
      · unfold D aim; split <;> omega
      intro y hl hr; unfold D aim; split <;> omega
    have t:x=4*a:=by omega
    subst x
    have hh := (p.q (k+m) (by omega)).mpr (by omega)
    let R:=duo a c P (4*a) (3*a+(k+m))
    have b : Narrow.even a P:=by
      unfold Narrow.even
      rw [Incline.double (i:=1) (x:=i) (by omega) (by omega) (by omega) (by omega) (by omega)]
      intro z l u
      unfold CrestPass.hole
      by_cases e:z=a
      · subst z;rw [show 3*a+a=4*a by omega];exact iff_of_false (fun h=>h p.top) (by omega)
      rw [p.q _ (by omega)];omega
    refine ⟨_,⟨hh,by unfold D;omega⟩,fun y l r=>.inr (by unfold D;omega),
      Narrow.bare (P:=R) s (kept s.toSize p.f (by omega) (by omega))
        ⟨⟨(p.q 0 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
        (fun z q=>p.stop z q.1.1) (.inr ?_)
        (Narrow.two (by omega) (by omega) (by omega) (by omega) p.top hh (by omega) b c) ?_⟩
    · rw [Nat.add_assoc]
      exact iff_of_false (fun q=>q.1.2 (.inl rfl)) (fun q=>q.2 (.inl rfl))
    rw [pop0 (by intro z l u q;exact q ⟨⟨(p.q _ (by omega)).mpr (by omega),
      by unfold D;omega⟩,by unfold D;omega⟩)];omega
  obtain ⟨j,rfl⟩ : ∃ j, x=3*a+j := ⟨x-3*a,by omega⟩
  obtain ⟨r1,r2⟩ := (p.q _ (by omega)).mp v
  exact ⟨3*a+(m+1),⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    fun _ _ _ => Or.inr (by unfold D;omega),center s p (by omega) (by omega) r2 (by omega)⟩

#print axioms risePlus
end
end Screen.DuoPass.Y
