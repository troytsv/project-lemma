import FanPassOddTip
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
theorem Side.base (_s : Size a c) (h : Side a c v P) : low a 2 P=2 := by
  unfold low
  rw [popfull (by
    intro y l b
    rcases show y=a ∨ y=a+1 by omega with rfl|rfl
    · exact h.l
    exact h.r)]
  omega

def parityExit (a c : Nat) (P : Board) (x : Nat) :=
  (ground a c P%2=1 ∧ (x=1 ∨ x=a)) ∨ (ground a c P%2=0 ∧ x=a+1)

theorem Side.exit (s : Size a c) (h : Side a c v P) (g : Legal a c P)
    (o : parityExit a c P x) : Lose a c (duo a c P x (a-1)) := by
  have := s.width;have := s.offset;have := h.odd
  unfold parityExit at o
  unfold duo
  rw [Ttest s (step g _) (i:=2) (by omega) (fun _ p => h.shape _ p.1)]
  have f : far a c 2 (cut a c P x)%2=1 := by
    unfold far
    rw [popEq (Q:=P) (by
      intro z _ _;exact ⟨fun p => p.1,fun p => ⟨p,by unfold D;omega⟩⟩)]
    exact h.farOdd
  have m := h.maxPt.keep (x:=x) ⟨h.maxPt.2.2.1,by
    have := h.maxPt.1;have := h.maxPt.2.1;unfold D;omega⟩
  by_cases b : x=a
  · subst x
    have y := survives (a:=a) (c:=c) (x:=a) h.r (by omega) (by omega)
    have l : low a 2 (cut a c P a)=1 := popSingle (by omega) (by omega) y (by
      intro z _ _ p;have := p.2;unfold D at this;omega)
    exact .inr ⟨by omega,f,1,v,⟨by omega,y,by
      intro z _ p;have := p.2;unfold D at this;omega⟩,m,by rw [grSame (by omega)];omega⟩
  have y := survives (a:=a) (c:=c) (x:=x) h.l (by omega) (by omega)
  have l : low a 2 (cut a c P x)=1 := popSingle (by omega) (by omega) y (by
    intro z _ _ p;have := p.2;unfold D at this;omega)
  refine .inr ⟨by omega,f,0,v,⟨by omega,y,by omega⟩,m,?_⟩
  by_cases k : x=1
  · subst x;have := grDrop (a:=a) (c:=c) h.o (by omega);omega
  rw [grSame (by omega)];omega

theorem Side.clear (s : Size a c) (h : Side a c v P) (g : Legal a c P)
    (o : (ground a c P%2=0 ∧ (x=1 ∨ x=a)) ∨ (ground a c P%2=1 ∧ x=a+1)) :
    Win a c (cut a c P x) := by
  have := s.width;have := s.offset
  have w := (clearF s g h.maxPt.2.2.1 (by omega) (by have := h.maxPt.2.1;omega)).1
  have y := survives (a:=a) (c:=c) (x:=x) w (by omega) (by omega)
  have keep {z} (p : P z) (k : z<x+a) (n : z≠x) (m : z<a+2)
      (u : z≠a-c-1) : duo a c P x (a-c-1) z :=
    survives (survives p n k) u (by omega)
  have tt := keep h.t (by omega) (by omega) (by omega) (by omega)
  have lowOnly := endAll s (P:=cut a c P x) (i:=2) (by omega) (fun _ p => h.shape _ p.1)
  have n := grDrop (a:=a) (c:=c) y (by omega)
  apply Play.pick y
  by_cases e : x=a
  · subst x;rw [grSame (x:=a) (by omega)] at n
    refine single s (pair g _ _) tt ?_
      (keep h.z (by omega) (by omega) (by omega) (by omega))
      (keep h.o (by omega) (by omega) (by omega) (by omega)) (fun p => h.d p.1.1)
      (keep h.r (by omega) (by omega) (by omega) (by omega)) (by omega)
    intro z p;have := lowOnly _ p;have := p.1.2;unfold D at this;omega
  refine singleton s (pair g _ _) tt (keep h.l (by omega) (by omega) (by omega) (by omega)) ?_ ?_
  · intro z p;have := lowOnly _ p;have := p.1.2;unfold D at this;omega
  by_cases f : x=1
  · subst x;have := grDrop (a:=a) (c:=c) h.o (by omega);omega
  rw [grSame (x:=x) (by omega)] at n;omega

theorem Side.farMove (s : Size a c) (h : Side a c v P) (g : Legal a c P)
    (p : P x) (l : 2*a+1-c+2≤x) (u : x<2*a-1) : Win a c (cut a c P x) := by
  have := s.width;have := s.offset
  have f : far a c 2 (cut a c P x)%2=0 := by
    have := dPop (a:=a) (c:=c) (by omega) l u p;have := h.farOdd
    unfold far at *;omega
  by_cases e : ground a c P%2=0
  · exact takeT s (step g _) (survives h.t (by omega) (by omega)) (by omega)
      (fun _ p => h.shape _ p.1) (by rwa [grSame (by omega)])
      (by unfold low;rw [cPop (by omega) (by omega)];have := h.base s;unfold low at this;omega) f
  have keep {z} (p : P z) (k : z≤a+1) (n : z≠a) : duo a c P x a z :=
    survives (survives p (by omega) (by omega)) n (by omega)
  refine Play.pick (survives h.l (by omega) (by omega)) (wings s (pair g _ _) (i:=2)
    ⟨keep h.t (by omega) (by omega),keep h.z (by omega) (by omega),
      .inr (.inr ⟨rfl,keep h.o (by omega) (by omega),fun p => h.d p.1.1,
        keep h.r (by omega) (by omega),by rw [grSame (by omega),grSame (by omega)];omega⟩)⟩
    ?_ ?_)
  · intro z p;have := h.shape _ p.1.1;have := p.2;unfold D at this;unfold rim;omega
  unfold far;rw [cPop (by omega) (by omega)];exact f
#print axioms Side.clear
#print axioms Side.exit
end
end Rim.Fans
