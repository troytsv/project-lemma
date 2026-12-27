import NearLineEdgeHingeMate
import NearLineMiddleProtectedSpineExtra
namespace NearPass.Hinge.Parcel
open Interval NearRim Band Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1200000


open Hall
structure Extra (a c r : Nat) (P : Board) : Prop extends Frame a c P where
  bound : ∀ z, P z → z<2*a+k a c
  pos : 0<r
  le : r<c-2
  even : r%2=0
  filled : ∀ i, i<r → P (2*a+i)
  gap : ¬P (2*a+r)
  upper : T a P a%2=0
  short : T a P (c-2)%2=0
  total : above a P%2=0
  zero : P a
  evenLow : U a P (c-2)%2=0
  matchB : EvenMate a c r P
  high : ∀ z, 2*a-3≤z → z<2*a → P z

theorem extraBase (s : Size a c) (ext : ExtendedELaw a c) (u : Extra a c r P)
    (f : Frame a c Q) (b : ∀ z, Q z → z<2*a+(c-2))
    (same : ∀ z, 2*a≤z → z<2*a+(c-2) → (Q z ↔ P z))
    (low : ∀ i, r≤i → i<c-2 → (Q (a+i) ↔ P (a+i)))
    (late : Q (2*a+(c-3)) → Q (2*a-2)) (v : above a Q%2=0) (d : Q (2*a-3) ∨ Q (2*a-2)) : Loss a c off Q := by
  have := s.width;have := s.offset;have := u.le;have := u.even
  refine ext f b u.pos (by omega) u.even (fun i l=>(same _ (by omega) (by omega)).mpr (u.filled i l))
    (fun q=>u.gap ((same _ (by omega) (by omega)).mp q)) ?_ v ?_ ?_
  · unfold T;rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),
      pop0 (l:=2*a+(c-2)) (by intro z l _ p;have := b _ p;omega),Nat.add_zero,popEq same]
    exact u.short
  · intro _
    by_cases z : Q (2*a+(c-3))
    · exact ⟨c-3,by omega,by rw [show a+k a c+(c-3)=2*a-2 by unfold k;omega];exact late z,
        fun i q=>by have :=b _ q;omega⟩
    have top : ∀ i, Q (2*a+i) → i≤c-4 := by
      intro i q;have := b _ q
      have d : i≠c-3 := fun e=>z (e ▸ q)
      omega
    rcases d with d|d
    · exact ⟨c-4,by omega,by rwa [show a+k a c+(c-4)=2*a-3 by unfold k;omega],top⟩
    exact ⟨c-3,by omega,by rwa [show a+k a c+(c-3)=2*a-2 by unfold k;omega],
      fun i p=>by have := top i p;omega⟩
  exact sameMate u.matchB low

theorem extraCut (s : Size a c) (ext : ExtendedELaw a c) (u : Extra a c r P)
    (l : a≤x) (p : P x) (h : x<a+(c-2)) : ¬Loss a c off (cut a c P x) := by
  have := s.width;have := s.offset
  let Q : Board := fun z=>P z ∧ z<2*a+(c-2)
  have f : Frame a c Q := by
    refine ⟨⟨fun _ p=>u.field.1 _ p.1,by intro x h;omega,?_⟩,fun z h p=>⟨u.base _ h p,by omega⟩⟩
    intro z p x t j; exact ⟨u.field.2.2 z p.1 x t j,by have := p.2;unfold D at j;omega⟩
  have loss : Loss a c off Q := by
    refine extraBase s ext u f (fun _ p=>p.2) (fun _ _ l=>and_iff_left l)
      (fun _ _ _=>and_iff_left (by omega)) (fun _=>⟨u.high _ (by omega) (by omega),by omega⟩) ?_ (.inr ⟨u.high _ (by omega) (by omega),by omega⟩)
    unfold above;rw [popEq (Q:=P) (fun _ _ _=>and_iff_left (by omega))];exact u.total
  have e : cut a c P x=cut a c Q x := by
    funext z;apply propext
    exact ⟨fun p=>⟨⟨p.1,by have := u.bound _ p.1;have := p.2;unfold k at *;unfold D at this;omega⟩,p.2⟩,
      fun p=>⟨p.1.1,p.2⟩⟩
  rw [e];exact fun h=>(recursion.mp loss).2 ⟨_,⟨p,by omega⟩,h⟩


theorem extraPair (s : Size a c) (ext : ExtendedELaw a c) (u : Extra a c r P)
    (q : P (a+(c-2))) (w : x=2*a-2 → ¬P (2*a+(c-3))) (l : a+(c-2)<x) (h : x<2*a) (p : P x) :
    pair a c P (a+(c-2)) x := by
  have := s.width;have := s.offset
  refine both q p (by omega) (by omega) (by omega)
    (extraBase s ext u (duoFrame u.toFrame (by omega) (by omega)) ?_ ?_ ?_ ?_ ?_ ?_)
  · intro z p;have := u.bound _ p.1.1;have := p.1.2;unfold k at *;unfold D at this;omega
  · intro z l h;exact duoSame (by omega) (by omega) (by omega) (by omega)
  · intro i _ v;exact duoSame (by omega) (by omega) (by omega) (by omega)
  · intro p;have ne : x≠2*a-2:=fun h=>w h p.1.1
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.high _ (by omega) (by omega))
  · have := duoCount (a:=a) (l:=a) (r:=2*a) q p
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
    have := u.total;unfold above at *;omega
  by_cases e : x=2*a-2
  · exact .inl ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.high _ (by omega) (by omega)))
  exact .inr ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.high _ (by omega) (by omega)))


#print axioms extraPair
end
end NearPass.Hinge.Parcel
