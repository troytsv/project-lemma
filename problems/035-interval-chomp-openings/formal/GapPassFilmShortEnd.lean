import GapPassFilmPair
import CrestPassDawnBright
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem twice (l:3*a<x) (u:x≤4*a) (h:P x) (v:3*a<y) (w:y≤4*a)
    (g:cut a c P x y) (d:hs a P%2=1):hs a (duo a c P x y)%2=1:=by
  unfold hs duo at *
  rw [←Narrow.toggle v w g c,←Narrow.toggle l u h c];omega

variable (s:Bounds a c k n) (p:Deck a c k n 2 P)
  (cap:∀ z,P z → z<5*a)
include s p cap

theorem Deck.clear (l:3*a+3≤x) (u:x≤3*a+n) (h:P x) (e:ys a k (cut a c P x)%2=0):
    Answer a c P x (4*a+1):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine ⟨h,⟨p.head,by unfold D;omega⟩,evenTop s _ (kept s.toSize p.f (by omega) (by omega))
    ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨p.q1,by unfold D;omega⟩,by unfold D;omega⟩
    (fun z l r=>⟨⟨p.upper _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩)
    (Narrow.oddPlus (by omega) (by omega) h (by omega) p.d c) ?_ ?_
    ⟨2,by omega,by omega,fun t=>p.gap t.1.1⟩⟩
  · intro z t l;have :=p.cap z t.1.1;have :=cap z t.1.1;have :=t.2;unfold D at this;omega
  unfold ys;rw [popEq (Q:=cut a c P x) (by intro z l r;exact and_iff_left (by unfold D;omega))]
  exact e

theorem Deck.singleY (l:3*a+3≤x) (u:x≤3*a+n) (h:P x) (e:ys a k (cut a c P x)%2=1)
    (yn:P (5*a-1)) (early:∀ r,3*a+3≤r → r<3*a+n → r≠x → ¬P r):
    Answer a c P x (4*a):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have xn:x<3*a+n:=by
    obtain ⟨z,l,r,pz⟩:=popPoint (show pop (cut a c P x) (4*a+k+1) (5*a)≠0 by unfold ys at e;omega)
    have :=pz.2;unfold D at this;omega
  have qn:P (3*a+n):=by
    have g:=(Gap.physicalD s.region).mp (show D a c (3*a+n) (5*a-1) by unfold D;omega)
    exact p.f.ok.2 _ yn _ (prepared s _ (by omega)) g.1 g.2
  have pa:cut a c P x (4*a):=⟨by rw [show 4*a=3*a+a by omega];exact p.upper _ (by omega) (by omega),
    by unfold D;omega⟩
  refine ⟨h,pa,Dawn.bright s (evenTop s) (closeBoth s).1
    ⟨⟨kept s.toSize p.f (by omega) (by omega),
      ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨p.q1,by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨p.head,by unfold D;omega⟩,by unfold D;omega⟩,?_⟩,
      fun t=>p.gap t.1.1,twice (by omega) (by omega) h (by omega) (by omega) pa p.d,?_⟩
    ⟨fun z l r=>⟨⟨p.upper _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      n,⟨by omega,by omega,⟨⟨qn,by unfold D;omega⟩,by unfold D;omega⟩,?_⟩,.inr rfl⟩⟩
  · intro z t l;have :=p.cap z t.1.1;have :=cap z t.1.1;have :=t.2;unfold D at this;omega
  · unfold ys;rw [popEq (Q:=cut a c P x) (by intro z l r;exact and_iff_left (by unfold D;omega))]
    exact e
  intro z l r t
  by_cases h:z=2
  · subst z;exact p.gap t.1.1
  exact early _ (by omega) (by omega) (by have :=t.1.2;unfold D at this;omega) t.1.1
#print axioms Deck.clear
#print axioms Deck.singleY
end
end Screen.DuoPass.Film
