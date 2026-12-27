import NearLineMiddleFlexCTall
import NearLineMiddlePassIsleStepSpec
import NearLineMiddleAnchorReserveBrief
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n w : Nat} {P Q R : Board}
set_option maxHeartbeats 1900000

theorem dawnLaw (s : Size a c) (rl : RunLaw a c) : DawnLaw a c := by
  intro i P t f u d j h e
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  obtain ⟨f,z,y,x,_⟩:=f
  obtain ⟨v,l,g⟩:=d
  by_cases b : 3*a+t≤v
  · exact rl f.toCore j h e ⟨v,b,g⟩
  have :=f.odd
  apply oddTail s f.toFrame f.fullB (f.before s (by omega) (by omega))
    (f.before s (by omega) (by omega)) j (by omega)
  rw [tally s (by omega) (fun _ j h=>f.before s j (by omega))]
  unfold Anchor.far
  rw [Gap.add _ (j:=2*a+k a c+t) (by omega) (by omega),
    pop0 (r:=2*a+k a c+t) (by intro w l r p;have :=p.2;unfold D at this;omega),
    Gap.add _ (l:=2*a+k a c+t) (j:=3*a-3) (by omega) (by omega),
    popfull (l:=2*a+k a c+t) (fun w l r=>⟨(f.fullC _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩),
    popSingle (l:=3*a-3) (x:=3*a-1) (by omega) (by omega) ⟨x,by unfold D;omega⟩ (by
      intro w l r p
      have : w≠3*a-3 := fun e=>z (e ▸ p.1)
      have : w≠3*a-2 := fun e=>y (e ▸ p.1)
      omega)]
  omega

namespace Isle
open Anchor.Reserve Switch Tall
variable {u v q d : Nat}

theorem briefAt (s : Size a c) (f : Flex a c i P)
    (n : ¬P (3*a+(c-4))) (g : BriefPoint a c P) : Quiet a c P (2*a+(c-3)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let Q := duo a c P (2*a+(c-3)) (a+(c-1))
  apply refute (y:=a+(c-1))
  obtain ⟨u,l,p,⟨v,e⟩,m⟩:=g
  have b : ∀ z,3*a≤z → (Q z ↔ P z ∧ z<3*a+(c-4)) := by
    intro z l;unfold Q;rw [duoEq];unfold D;apply and_congr_right;intro r
    have : z≠3*a+(c-4) := fun h=>n (h ▸ r)
    omega
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),
    briefLaw s (P:=Q) ⟨duoFrame f.toFrame (by omega) (by omega),?_,?_,?_,
      u,by omega,⟨v,e.byEq (fun z j h=>(b _ j).trans (and_iff_left (by omega)))⟩,
      (b _ (by omega)).mpr ⟨p,by omega⟩,?_⟩⟩
  · intro z j h;unfold Q;rw [duoEq,and_iff_right (f.fullB _ j h)];unfold D;omega
  · intro z j h;unfold Q;rw [duoEq];unfold D
    exact ⟨by rintro ⟨_,_⟩;omega,fun p=>⟨f.before s j (by omega),by omega⟩⟩
  · intro z p;by_cases j : 3*a≤z
    · have := (b _ j).mp p;omega
    omega
  intro z j v;exact m _ j ((b _ (by omega)).mp v).2 v.1.1

theorem near (s : Size a c) (f : Four a c i P) (r : i<a-4)
    (d : Ready a c P ∨ BriefPoint a c P) (u : t<c-2) : Quiet a c P (2*a+t) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  by_cases y : t%2=0 ∨ P (3*a+(t-1))
  · exact f.1.shallow s u y
  have o : t%2=1 := by omega
  by_cases h : t<c-3
  · exact refute (f.1.pen s (pen s) h o f.2.1 (by omega))
  have : t=c-3 := by omega
  subst t
  have n : ¬P (3*a+(c-4)) := fun p=>y (.inr (by rwa [show c-3-1=c-4 by omega]))
  rcases d with d|d
  · have bad:=d.resolve_left n
    rcases Flex.lastFault (P:=P) (a:=a) (n:=c) (w:=2) o (by omega) rfl with al|⟨w,l,b,g,k,m⟩
    · rw [show c-3-1=c-4 by omega] at al;exact False.elim (bad al)
    exact cutPair s f.1 u o (by rwa [show c-3-1=c-4 by omega]) l b g k m
  exact briefAt s f.1 n d

#print axioms near
#print axioms dawnLaw
end Isle
end
end NearPass.Index
