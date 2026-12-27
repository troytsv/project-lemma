import FanPassTipA
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
theorem EvenTip.left (s : Size a c) (h : EvenTip a c i v P) (g : Legal a c P) :
    Win a c (cut a c P a) := by
  have := s.width;have := s.offset;have := h.size
  have t := survives (a:=a) (c:=c) (x:=a) h.t (by omega) (by omega)
  have keep (y) (l : y<a-c) (k : y≠i) := survives (a:=a) (c:=c) (x:=a)
    ((h.m y l).mpr k) (by omega) (by omega)
  by_cases e : i=2
  · subst i
    exact Play.exit ⟨t,.inr ⟨iff_of_true (keep 1 (by omega) (by omega))
       (fun p => (h.m _ (by omega)).mp p.1 rfl),gone _ _ _ _,fun p =>
        h.gap.1 (by rw [show 2-1=1 by omega];exact p.1)⟩⟩
  have n := grMiss s (by omega) h.m
  have y := keep (a-c-1) (by omega) (by omega)
  refine Play.pick y (three s (pair g _ _) (survives t (by omega) (by omega))
    (i:=i) (by omega) (endAll s (by omega) (P:=cut a c P a) (fun _ p => h.r _ p.1))
    (survives (keep _ (by omega) (by omega)) (by omega) (by omega))
    (survives (keep _ (by omega) (by omega)) (by omega) (by omega))
    (survives (keep _ (by omega) (by omega)) (by omega) (by omega))
    (fun p => gone _ _ _ _ p.1) ?_ ?_ ?_)
  · have := grDrop (a:=a) (c:=c) y (by omega)
    rw [grSame (x:=a) (by omega)] at this;omega
  · unfold Fans.low;rw [cPop (by omega) (by omega)]
    have := dPop (a:=a) (c:=c) (l:=a) (r:=a+i) (by omega) (by omega) (by omega) h.p
    have := h.low;unfold Fans.low at this;omega
  intro f
  have p := (h.l (a+1) (a+2) ⟨by omega,by omega,by omega,by omega⟩).mpr f.2.1.1.1
  exact f.2.2 _ (by omega) (survives (survives p (by omega) (by omega)) (by omega) (by omega))

theorem EvenTip.across (s : Size a c) (h : EvenTip a c i v P)
    (g : Legal a c P) (q : P x) (w : x=2*a ∨ 2*a+1-c+i≤x ∧ x<2*a-1) :
    Win a c (cut a c P x) := by
  have := s.width;have := s.offset;have := h.size;have := h.b.1;have := h.b.2.1
  have y : ∃ y, cut a c P x y ∧ ((x=2*a ∧ 2*a+1-c+i≤y ∧ y<2*a-1) ∨
      y=2*a ∧ 2*a+1-c+i≤x ∧ x<2*a-1) := by
    rcases w with e|e
    · exact ⟨_,survives h.b.2.2.1 (by omega) (by omega),.inl (by omega)⟩
    exact ⟨_,survives h.d (by omega) (by omega),.inr (by omega)⟩
  obtain ⟨y,b,d⟩ := y
  refine Play.pick b (extended s (pair g _ _)
    (survives (survives h.t (by omega) (by omega)) (by omega) (by omega))
    (i:=i) (by omega) (by omega) (missLate (missLate h.m (by omega)) (by omega))
    (fun _ p => h.r _ p.1.1)
    (survives (survives h.p (by omega) (by omega)) (by omega) (by omega))
    (by intro p;have := p.1.2;have := p.2;unfold D at *;omega) ?_ ?_ ?_)
  · unfold Fans.low;rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]
    exact h.low
  · have := h.top;unfold Fans.top at *
    have := popDrop (P:=P) (Q:=duo a c P x y) (l:=2*a) (r:=2*a+i)
      (by omega) (by omega) h.d (by
        intro t _ _;unfold duo cut D;rw [and_assoc];exact and_congr_right fun _ => by omega)
    unfold duo at this;omega
  obtain ⟨z,u,v,p,m⟩ : ∃ z, 2*a+1-c+i≤z ∧ z<2*a-1 ∧ P z ∧
      (x=z ∧ y=2*a ∨ y=z ∧ x=2*a) := by
    rcases d with v|v
    · exact ⟨y,v.2.1,v.2.2,b.1,.inr ⟨rfl,v.1⟩⟩
    exact ⟨x,v.2.1,v.2.2,q,.inl ⟨rfl,v.1⟩⟩
  have := h.f;unfold far at *
  have := popDrop (P:=P) (Q:=duo a c P x y) u v p (by
    intro t _ _;unfold duo cut D;rw [and_assoc];exact and_congr_right fun _ => by omega)
  unfold duo at this;omega
#print axioms EvenTip.across
end
end Rim.Fans
