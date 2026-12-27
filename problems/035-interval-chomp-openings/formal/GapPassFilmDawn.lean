import GapPassFilmEnds
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
theorem railMove (s:Bounds a c k n) (h:Rail a c k P) (d:hs a P%2=0) (o:ys a k P%2=1)
    (z:¬P (3*a+2)) : ¬Loss a c off P := by
  obtain ⟨j,q,r⟩:=Dawn.bounce s h d o z
  intro l;apply (Interval.recursion.mp l).2
  refine ⟨_,q,?_⟩
  rcases r with r|⟨r,z'|z'⟩
  · exact r
  · exact Dawn.bright s (evenTop s) (closeBoth s).1 r z'
  exact r.loss s (evenTop s) (closeBoth s).1 z'

variable (s:Bounds a c k n) (p:Deck a c k n j P)
include s p
theorem Deck.dawn (full:4≤j → ∀ z,z≤a → (P (3*a+z) ↔ z≠j)) (o:ys a k P%2=1) :
    ¬goodAt a c off P (4*a):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  rintro ⟨h,d⟩
  let R:=cut a c P (4*a)
  have f:Room a c (3*a) R:=⟨p.f.toReady.keep s.toSize (by omega),
    fun z l u=>⟨p.f.haveAt _ l u,by unfold D;omega⟩⟩
  have hd:hs a R%2=0:=by
    unfold hs R;rw [←Narrow.toggle (by omega) (by omega) h c]
    have :=p.d;unfold hs at this;omega
  have cap (z) (r:R z) (l:4*a≤z) :
      (4*a<z ∧ z<4*a+j) ∨ (4*a+k+j<z ∧ z<5*a):=by
    have :=p.cap _ r.1;unfold R cut D at r;omega
  by_cases eq:j=2
  · refine railMove (P:=R) s ⟨f,⟨p.q0,by unfold D;omega⟩,⟨p.q1,by unfold D;omega⟩,
      ⟨p.head,by unfold D;omega⟩,fun z t l=>by have :=cap z t l;omega⟩ hd ?_
      (fun g=>p.gap (eq.symm ▸ g.1)) d
    unfold ys;rw [popEq (Q:=P) (by intro z l u;exact and_iff_left (by unfold D;omega))]
    exact o
  let T:=duo a c P (4*a) (3*a+2)
  have q2: R (3*a+2):=⟨(p.q23 (by omega)).1,by unfold D;omega⟩
  apply (Interval.recursion.mp d).2
  refine ⟨_,q2,Dawn.lane2 s (P:=T) (i:=j) (evenTop s) (closeBoth s).1
    ⟨⟨CrestPass.kept s.toSize p.f (by omega) (by omega),⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨p.q1,by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨p.head,by unfold D;omega⟩,by unfold D;omega⟩,?_⟩,?_,?_⟩ (by omega) (by omega) ?_⟩
  · intro z g l;have :=cap _ g.1 l;have :=g.2;unfold D at this;omega
  · intro z l u;unfold T duo cut D;rw [full (by omega) _ (by omega)];omega
  · change hs a (cut a c R (3*a+2))%2=1
    unfold hs at hd ⊢;rw [←Narrow.toggle (by omega) (by omega) q2 c];omega
  unfold ys
  rw [popEq (Q:=P)]
  · exact o
  intro z l u;refine ⟨fun g=>g.1.1,fun g=>?_⟩
  have :=p.cap z g
  exact ⟨⟨g,by unfold D;omega⟩,by unfold D;omega⟩
#print axioms Deck.dawn
end
end Screen.DuoPass.Film
