import GapPassFilmThin
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable (s:Bounds a c k n) (p:Deck a c k n 2 P)
  (cap:∀ z,P z → z<5*a)
include s p cap

theorem Deck.firstShort (yn:P (5*a-1)) : Answer a c P (3*a+1) (5*a-1):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine ⟨p.q1,⟨yn,by unfold D;omega⟩,paired s (kept s.toSize p.f (by omega) (by omega))
    ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩
    (fun t=>t.1.2 (.inl rfl))
    (fun z l r=>⟨⟨p.upper _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩) ?_
    (Narrow.oddPlus (by omega) (by omega) p.q1 (by omega) p.d c)
    ((p.unseat s (by omega) (by omega) yn).resolve_right (fun t=>by have :=cap _ t.2;omega)) ?_
    (fun t=>t.2 (.inl (by omega)))⟩
  · intro z t l;have :=p.cap _ t.1.1;have :=cap _ t.1.1;have :=t.1.2;unfold D at this;omega
  exact iff_of_true ⟨⟨by rw [show 4*a=3*a+a by omega];exact p.upper _ (by omega) (by omega),
    by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨p.upper _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩

theorem Deck.short : Loss a c off P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction w:count P (5*a) using Nat.strongRecOn generalizing P with
  | ind t ih =>
    have o:=p.noTip s (by intro g;have :=cap _ g;omega)
    by_cases yn:P (5*a-1)
    case neg =>
      refine smallOdd s p.f p.q0 p.q1 p.gap ?_ p.head ?_ p.d o
      · rw [Nat.add_assoc]
        exact iff_of_true (by rw [show 4*a=3*a+a by omega];exact p.upper _ (by omega) (by omega))
          (p.upper _ (by omega) (by omega))
      intro z g l;have :=p.cap z g;have :=cap z g;have :z≠5*a-1:=fun e=>yn (e ▸ g);omega
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,h,d⟩
    have step (y) (py:cut a c P x y) (r:Deck a c k n 2 (duo a c P x y)):False:=by
      have dec:=size_down (Q:=duo a c P x y) (fun _ t=>t.1.1) h
        (fun t=>t.1.2 (.inl rfl)) (5*a) (cap _ h)
      exact (Interval.recursion.mp d).2 ⟨y,py,ih _ (w ▸ dec) r (fun z t=>cap _ t.1.1) rfl⟩
    by_cases high:4*a+1<x
    · have :=p.cap _ h;have :=cap _ h
      by_cases last:x=5*a-1
      · subst x;exact ((p.firstShort s cap yn).flip (by unfold D;omega)).reject ⟨h,d⟩
      have ev:pop P (4*a+k+1) (5*a-1)%2=0:=by
        have t:=grow P (show 4*a+k+1≤5*a-1 by omega)
        rw [bit1 yn,show 5*a-1+1=5*a by omega] at t
        unfold ys at o;omega
      obtain ⟨y,l,r,g,b⟩:=popOther (by omega) (by omega) h ev
      exact step y ⟨g,by unfold D;omega⟩ (p.remove s h g b (by omega) (by omega) (.inl (by omega)))
    by_cases low:x≤3*a ∨ 3*a+n<x
    · exact p.stop s (by omega) h (by omega) ⟨h,d⟩
    by_cases first:x=3*a+1
    · subst x;exact (p.firstShort s cap yn).reject ⟨h,d⟩
    have :x≠3*a+2:=fun e=>p.gap (e ▸ h)
    by_cases e:ys a k (cut a c P x)%2=0
    · exact (p.clear s cap (by omega) (by omega) h e).reject ⟨h,d⟩
    have eo:ys a k (cut a c P x)%2=1:=by omega
    have xn:x<3*a+n:=by
      unfold ys at eo
      obtain ⟨z,l,r,pz⟩:=popPoint (show pop (cut a c P x) (4*a+k+1) (5*a)≠0 by omega)
      have :=pz.2;unfold D at this;omega
    have ny:cut a c P x (5*a-1):=⟨yn,by unfold D;omega⟩
    by_cases early:pop (cut a c P x) (4*a+k+1) (5*a-1)=0
    case neg => exact p.thin s (by omega) (by omega) h eo ny early ⟨h,d⟩
    by_cases hit:∃ y,3*a+3≤y ∧ y<3*a+n ∧ y≠x ∧ P y
    · obtain ⟨y,l,r,b,g⟩:=hit
      exact step _ ⟨g,by unfold D;omega⟩ (p.redo s cap (by omega) (by omega) h ny early l r b g)
    exact (p.singleY s cap (by omega) (by omega) h eo yn
      (fun r l u b p=>hit ⟨r,l,u,b,p⟩)).reject ⟨h,d⟩

#print axioms Deck.short
end
end Screen.DuoPass.Film
