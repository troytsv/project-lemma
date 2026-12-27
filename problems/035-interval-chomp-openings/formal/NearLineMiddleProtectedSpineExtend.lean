import NearLineMiddleProtectedSpineTail
import NearLineMiddleLowCBasic
import NearLineMiddleAnchorPenSpec
namespace NearPass.SpineBand
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

structure Extra (a c r : Nat) (P : Board) : Prop extends Frame a c P where
  bound : ∀ z, P z → z<2*a+k a c
  pos : 0<r
  le : r<c-2
  even : r%2=0
  filled : ∀ i, i<r → P (2*a+i)
  gap : ¬P (2*a+r)
  late : ¬P (2*a+(c-3))
  upper : T a P a%2=0
  short : T a P (c-2)%2=0
  total : above a P%2=0
  low : ∀ i, i≤c-2 → P (a+i)
  high : ∀ z, 2*a-3≤z → z<2*a → P z

theorem extraBase (s : Size a c) (ext : ExtendedELaw a c) (u : Extra a c r P)
    (f : Frame a c Q) (b : ∀ z, Q z → z<2*a+(c-2))
    (same : ∀ z, 2*a≤z → z<2*a+(c-2) → (Q z ↔ P z))
    (low : ∀ i, i<c-2 → Q (a+i))
    (v : above a Q%2=0) (d : Q (2*a-3) ∨ Q (2*a-2)) : Loss a c off Q := by
  have := s.width;have := s.offset;have := u.le;have := u.even
  refine ext f b u.pos (by omega) u.even (fun i l=>(same _ (by omega) (by omega)).mpr (u.filled i l))
    (fun q=>u.gap ((same _ (by omega) (by omega)).mp q)) ?_ v ?_ ?_
  · unfold T;rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),
      pop0 (l:=2*a+(c-2)) (by intro z l _ p;have := b _ p;omega),Nat.add_zero,popEq same]
    exact u.short
  · intro _
    have top : ∀ i, Q (2*a+i) → i≤c-4 := by
      intro i q;have := b _ q
      have d : i≠c-3 := fun e=>u.late (e ▸ (same _ (by omega) (by omega)).mp q)
      omega
    rcases d with d|d
    · exact ⟨c-4,by omega,by rwa [show a+k a c+(c-4)=2*a-3 by unfold k;omega],top⟩
    exact ⟨c-3,by omega,by rwa [show a+k a c+(c-3)=2*a-2 by unfold k;omega],
      fun i p=>by have := top i p;omega⟩
  refine ⟨fun i=>i-1,?_⟩
  intro i l h p o;dsimp only
  exact ⟨by omega,by omega,by omega,low _ (by omega),by intros;omega⟩

theorem extraCut (s : Size a c) (ext : ExtendedELaw a c) (u : Extra a c r P)
    (l : a≤x) (p : P x) (h : x<a+(c-2)) : ¬Loss a c off (cut a c P x) := by
  have := s.width;have := s.offset
  let Q : Board := fun z=>P z ∧ z<2*a+(c-2)
  have f : Frame a c Q := by
    refine ⟨⟨fun _ p=>u.field.1 _ p.1,by intro x h;omega,?_⟩,fun z h p=>⟨u.base _ h p,by omega⟩⟩
    intro z p x t j; exact ⟨u.field.2.2 z p.1 x t j,by have := p.2;unfold D at j;omega⟩
  have loss : Loss a c off Q := by
    refine extraBase s ext u f (fun _ p=>p.2) (fun _ _ l=>and_iff_left l)
      (fun _ t=>⟨u.low _ (by omega),by omega⟩) ?_ (.inr ⟨u.high _ (by omega) (by omega),by omega⟩)
    unfold above;rw [popEq (Q:=P) (fun _ _ _=>and_iff_left (by omega))];exact u.total
  have e : cut a c P x=cut a c Q x := by
    funext z;apply propext
    exact ⟨fun p=>⟨⟨p.1,by have := u.bound _ p.1;have := p.2;unfold k at *;unfold D at this;omega⟩,p.2⟩,
      fun p=>⟨p.1.1,p.2⟩⟩
  rw [e];exact fun h=>(recursion.mp loss).2 ⟨_,⟨p,by omega⟩,h⟩

#print axioms extraCut
end
end NearPass.SpineBand
