import NearLineMiddleFlexCTallFour
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n w : Nat} {P Q R : Board}
set_option maxHeartbeats 1900000
namespace Tall
open Anchor.Reserve Switch
variable {u v q d : Nat}

structure Last (a c t : Nat) (P : Board) : Prop extends Flex a c (a-4) P where
  blank : ¬P (3*a-3)
  last : P (3*a-1)
  flag : t=3*a-2 ∨ t=4*a-5
  early : P (3*a-2) ↔ t=3*a-2
  late : P (4*a-5) ↔ t=4*a-5

theorem Last.live (h : Last a c t P) : P t := by
  rcases h.flag with b|b
  · exact b.symm ▸ h.early.mpr b
  exact b.symm ▸ h.late.mpr b

theorem Last.near (s : Size a c) (h : Last a c t P) (e : End3 a c P)
    (u : i<c-2) : Quiet a c P (2*a+i) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  rcases h.flag with d|d
  · obtain ⟨w,l,v,p,r,_⟩:=e
    exact ordinary s h.toFlex h.blank (iff_of_true (h.early.mpr d) h.last)
      (.inl ⟨w,l,r,fun _=>p⟩) u
  by_cases y : i%2=0 ∨ P (3*a+(i-1))
  · exact h.shallow s u y
  by_cases b : i=c-3
  · subst i;exact smallEnd s h.toCore (fun p=>by have :=h.early.mp p;omega) h.blank
  exact refute (h.pen s (pen s) (by omega : i<c-3) (by omega) h.blank (by
    intro _ _;rw [show 3*a+(a-4)-1=4*a-5 by omega];exact h.late.mpr d))

theorem Last.nonD (s : Size a c) (fl : FlankLaw a c) (h : Last a c t P) (e : End3 a c P) :
    pair a c P (3*a-1) t := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.flag
  let Q := duo a c P (3*a-1) t
  have eq : ∀ z,3*a≤z → z<3*a+(c-2) → (Q z ↔ P z) := by
    intro z l r;unfold Q;rw [duoEq,and_iff_left (by unfold D;omega)]
  obtain ⟨u,l,v,p,r,m⟩:=e
  have tr : Trace Q (3*a) (3*a+u) 3 := r.byEq (fun _ j w=>eq _ j (by omega))
  have b := (eq _ (by omega) (by omega)).mpr p
  have tail : ∀ z,3*a+u<z → z<3*a+(c-2) → ¬Q z := fun _ j w x=>m _ j w x.1.1
  have ans:=finalOdd s (P:=Q) ⟨u,l,v,b,tr,tail⟩
  apply both h.last h.live (by omega) (by omega) (by omega)
  apply capZero s fl (P:=Q)
    (keep s (keep s h.toFlex (by unfold Spike;omega)) (by unfold Spike;omega))
    (fun x=>h.blank x.1.1) (fun x=>x.2 (.inl (h.early.mp x.1.1)))
    (fun x=>x.1.2 (.inl rfl)) (fun x=>x.2 (.inl (h.late.mp x.1.1)))
    ans.2 ans.1 ⟨u,v,b,⟨_,tr⟩,.inl ⟨by omega,tail⟩⟩ (.inl ⟨u,l,tr,fun _=>b⟩)

theorem Last.crown (s : Size a c) (fl : FlankLaw a c) (dl : DryLaw a c)
    (rl : RunLaw a c) (cl : CanLaw a c) (h : Last a c t P)
    (l : c-4≤u) (v : u<c-2) (r : Trace P (3*a) (3*a+u) 3)
    (m : ∀ z,3*a+u<z → z<3*a+(c-2) → ¬P z) : Quiet a c P (3*a+u) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=h.flag
  let Q:=duo a c P (3*a+u) t
  have g:=keep s h.toFlex (x:=3*a+u) (by unfold Spike;omega)
  by_cases bad : Bad a c (cut a c P (3*a+u))
  · exact fun w=>badWin s g bad w.2
  apply refute (y:=t)
  refine ⟨survives h.live (by omega) (by omega),fourLaw s fl dl rl cl (P:=Q)
    ⟨keep s g (by unfold Spike;omega),fun p=>h.blank p.1.1,
      fun p=>p.2 (.inl (h.early.mp p.1.1)),⟨⟨h.last,by unfold D;omega⟩,by unfold D;omega⟩,
      fun _ p=>p.2 (.inl (h.late.mp p.1.1))⟩ ?_ ?_⟩
  · refine Trace.fill (i:=3*a+u) (r.byEq ?_) (by omega) ?_
    · intro z b y;unfold Q;rw [duoEq,and_iff_left (by unfold D;omega)]
    intro z b y p
    have : z≠3*a+u:=fun e=>p.1.2 (.inl (by omega))
    exact m _ (by omega) y p.1.1
  apply belowBad s bad
  intro z j v;exact and_iff_left (by unfold D;omega)

theorem Last.step (s : Size a c) (h : Last a c t P)
    (v : j<c-2) : Last a c t (cut a c P (3*a+j)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  exact ⟨keep s h.toFlex (by unfold Spike;omega),fun p=>h.blank p.1,⟨h.last,by unfold D;omega⟩,
    h.flag,⟨fun p=>h.early.mp p.1,fun w=>⟨h.early.mpr w,by unfold D;omega⟩⟩,
    ⟨fun p=>h.late.mp p.1,fun w=>⟨h.late.mpr w,by unfold D;omega⟩⟩⟩

#print axioms Last.nonD
#print axioms Last.crown
#print axioms Last.near
end Tall
end
end NearPass.Index
