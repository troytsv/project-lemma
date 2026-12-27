import NearLineMiddleHighABandRail
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c i j x y z b r t : Nat} {P : Board}

namespace Mid
structure State (a c j : Nat) (P : Board) : Prop where
  frame : Frame a c P
  lo : c-2≤j
  hi : j<k a c
  zone : ∀ z, P z → z<2*a+j ∨ 3*a+(j-(c-1))≤z ∧ z<3*a+j
  left : ∀ z, a≤z → z<a+(c-2) → P z
  right : ∀ z, a+k a c≤z → z<2*a → P z
  row : ∀ z, 2*a≤z → z<2*a+(c-2) → P z
  bEven : above a P%2=0
  cEven : T a P a%2=0
  start : pop P (3*a) (3*a+(c-2))%2=0
  stop : pop P (3*a+(c-2)) (3*a+j)%2=0

theorem State.free (s : Size a c) (hl : HighLaw a c) (u : State a c j P) :
    Hall.AFree a c P := by
  have := s.offset; have := s.width; have := s.even
  have b := u.left a (by omega) (by omega)
  apply Hall.classify s (lowLaw s) hl u.frame
  · rintro t v ⟨g,r,⟨_,w,_,m,o⟩|⟨_,_,h,_⟩⟩
    · exact m.2 0 (by omega) b
    unfold H at h
    rw [popfull (by intro x l d; exact u.right _ (by omega) d)] at h
    unfold U at g
    rw [popfull (by intro x l d; exact u.left _ l (by omega))] at g
    unfold k at h; omega
  intro r l g
  obtain ⟨t,_,m,e,_⟩ := g.minOdd
  exact m.2 0 (by omega) b

theorem State.last (s : Size a c) (u : State a c j P) : P (2*a-1) := by
  have := s.offset; have := s.width
  exact u.right _ (by unfold k;omega) (by omega)

theorem State.vanish (s : Size a c) (u : State a c j P)
    (v : duo a c P x (2*a-1) z) : z<2*a+j := by
  have := s.offset;have := s.width; have := u.hi; have := u.zone z v.1.1
  have := v.2; unfold D k at *;omega

theorem State.shell (s : Size a c) (u : State a c j P)
    (l : a≤x) (r : x<a+(c-2)) (p : P x) (e : x%2=a%2) :
    Shell a c (x-a) (duo a c P x (2*a-1)) := by
  have := s.offset;have := s.width; have := s.even; have := u.hi
  have b := u.last s
  have g : ∀ z, z<2*a → (duo a c P x (2*a-1) z ↔ P z ∧ z≠x ∧ z≠2*a-1) :=
    fun _ t => duoBefore (by omega) (by omega)
  have d : ∀ z, 2*a≤z → z<2*a+(x-a) → duo a c P x (2*a-1) z := by
    intro z i t
    exact (prefixC s l (by omega) (by omega) (by omega) i (by unfold k at *;omega)).mpr
      ⟨u.row z i (by omega),by omega⟩
  refine ⟨duoFrame u.frame l (by omega),by omega,by omega,?_,fun t=>t.2 (.inl rfl),?_,?_,?_,?_,?_,?_⟩
  · rw [show a+(x-a)=x by omega]; exact fun t => t.1.2 (.inl rfl)
  · intro z t
    have := u.vanish s t; have := t.1.2; unfold D k at *; omega
  · intro z i t h
    rw [g _ (by omega),g _ (by omega)]
    exact iff_of_true ⟨u.left _ i (by omega),by omega,by omega⟩
      ⟨u.left _ (by omega) (by omega),by omega,by omega⟩
  · intro z i t h
    rw [g _ (by omega),g _ (by omega)]
    exact iff_of_true ⟨u.left _ (by omega) (by omega),by omega,by omega⟩
      ⟨u.left _ (by omega) (by omega),by omega,by omega⟩
  · intro z i t h
    unfold k at i h
    rw [g _ (by omega),g _ (by omega)]
    exact iff_of_true ⟨u.right _ i (by omega),by omega,by omega⟩
      ⟨u.right _ (by unfold k; omega) (by omega),by omega,by omega⟩
  · intro z i t h
    exact iff_of_true (d _ i t) (d _ (by omega) (by omega))
  have v := duoCount (a:=a) p b (by omega) l (show x<2*a by omega) (by omega) (by omega) (by omega) c
  have := u.bEven; unfold above at *; omega

theorem State.lowOdd (s : Size a c) (u : State a c j P)
    (l : a≤x) (r : x<a+(c-2)) (p : P x) (e : x%2≠a%2) :
    goodAt a c off (cut a c P x) (c-2) := by
  have := s.offset;have := s.width; have := s.even
  apply (lowLaw s _ (u.frame.keep l) _ (by omega)).mpr
  have d : U a (cut a c P x) (c-2)+1=a+(c-2)-a := by
    have w := dPop (a:=a) (c:=c) (by omega) l r p
    rw [popfull (P:=P) u.left] at w; exact w
  have g := survives (a:=a) (c:=c) (x:=x) (u.last s) (by omega) (by omega)
  have h : H a c (cut a c P x) (c-2)=1 := by
    unfold H k; exact popSingle (by omega) (by omega) g (by intro z i j _; omega)
  have q : cut a c P x (2*a) := survives (u.row _ (by omega) (by omega)) (by omega) (by omega)
  have t : T a (cut a c P x) (c-2)=x+a-2*a := by
    unfold T
    rw [Gap.add _ (j:=x+a) (by omega) (by omega),
      popfull (by intro z i j; exact survives (u.row z i (by omega)) (by omega) j),
      pop0 (by intro z i j v; exact v.2 (by unfold D;omega)),Nat.add_zero]
  exact ⟨by omega,by omega,.inr ⟨q,by omega,h,g⟩⟩
end Mid
end
end NearPass.Band
