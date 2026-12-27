import NearLineMiddlePassOriginSpec
import NearLineMiddleAnchorShiftSpec
import NearLineMiddleProtectedSpec
import NearLineMiddleAnchorBase
namespace NearPass.Anchor
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Wing (a c : Nat) (P : Board) extends Frame a c P where
  zero : P a
  bp : pairs P (a+1) (a+(c-3))
  high : ∀ i, c-3≤i → i<a → P (a+i)
  origin : P (2*a)
  cp : pairs P (2*a+1) (2*a+(c-3))
  gap : ∀ i, c-3≤i → i<k a c → ¬P (2*a+i)
  strict : ∀ i j, i<c-3 → P (2*a+i) → j<c-1 → P (2*a+k a c+j) → i<j
  roof : ∀ z, P z → z<3*a+(c-3)

structure Shift (a c : Nat) (P : Board) extends Wing a c P where
  even : Hall.F a c P%2=0
  blank : ¬P (3*a)
  dp : pairs P (3*a+1) (3*a+(c-3))

theorem firstBit (p : P i) (h : i<j) : pop P i j = 1 + pop P (i+1) j := by
  rw [Gap.add _ (j:=i+1) (by omega) (by omega),
    popfull (r:=i+1) (by intro z l v; rwa [show z=i by omega])]
  omega

theorem oddFrom (p : P i) (h : i<j) (w : pairs P (i+1) j) (v : j%2=(i+1)%2) :
    pop P i j%2=1 := by
  rw [firstBit p h]
  have := w.even v; omega

theorem fullAt (b : ∀ i, c-3≤i → i<a → P (a+i)) (l : a+(c-3)≤z) (r : z<2*a) : P z := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
  exact b _ (by omega) (by omega)

theorem highCount (s : Size a c) (b : ∀ i, c-3≤i → i<a → P (a+i)) (_v : t≤c-2) :
    H a c P t=c-1-t := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  unfold H; rw [popfull (fun z j l => fullAt b (by omega) l)]; omega

theorem Wing.ub (s : Size a c) (h : Wing a c P) : U a P (c-3)%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  exact oddFrom h.zero (by omega) h.bp (by omega)

theorem Wing.low (s : Size a c) (h : Wing a c P) : U a P (c-2)%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have o := h.ub s; unfold U at *
  rw [Gap.add _ (j:=a+(c-3)) (by omega) (by omega),
    popfull (l:=a+(c-3)) (fun z l r => fullAt h.high l (by omega))]
  omega

theorem Wing.total (s : Size a c) (h : Wing a c P) : above a P%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have o := h.ub s; unfold U at o; unfold above
  rw [Gap.add _ (j:=a+(c-3)) (by omega) (by omega),
    popfull (l:=a+(c-3)) (fun z l r => fullAt h.high l (by omega))]
  omega

theorem Wing.small (s : Size a c) (h : Wing a c P) : T a P (c-3)%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  exact oddFrom h.origin (by omega) h.cp (by omega)

theorem Wing.lowC (s : Size a c) (h : Wing a c P) : T a P (c-2)%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have o := h.small s; unfold T at *
  rw [Gap.add _ (j:=2*a+(c-3)) (by omega) (by omega),
    pop0 (l:=2*a+(c-3)) (by intro z l r; rw [show z=2*a+(c-3) by omega]; exact h.gap _ (by omega) (by omega))]
  omega

theorem noAttack (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Frame a c P) (z : P a) (b : ∀ i, c-3≤i → i<a → P (a+i))
    (k' : U a P (c-2)%2=0 ∨ T a P (c-2)%2=0) : Hall.AFree a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply Hall.classify s ll hl f _ (fun _ _ => noHigh z)
  rintro i l ⟨o,_,⟨_,_,_,m,w⟩|⟨_,v,n,_⟩⟩
  · exact m.2 0 (by omega) z
  have j := highCount (t:=i) s b (by omega)
  have e : i=c-2 := by omega
  subst i; omega

theorem Wing.zeroMove (s : Size a c) (ll : LowLaw a c) (h : Wing a c P) :
    won a c (cut a c P a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  obtain ⟨b,j,m,o⟩ := shiftMin s (by omega) (by omega) (by omega)
    h.bp (h.high _ (by omega) (by omega))
  apply oddZero (t:=b+1) s ll h.toFrame h.zero (by omega) (by omega) _ _ ⟨_,by omega,m,o⟩
  · unfold U
    rw [firstBit h.zero (by omega),Gap.add _ (j:=a+b) (by omega) (by omega)]
    rw [pop0 (l:=a+1) (r:=a+b) (by
      intro z l v p
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
      exact m.2 i (by omega) (survives p (by omega) (by omega))),
      popfull (l:=a+b) (by intro z l v; rw [show z=a+b by omega]; exact m.1.1)]
    omega
  rw [highCount s h.high (by omega)]
  omega

theorem oneTest (s : Size a c) (ll : LowLaw a c) (f : Frame a c P)
    (q : P (2*a)) (p : P (2*a-1)) (v : t≤c-2)
    (u : U a P t%2=1) (w : T a P t%2=1) (d : H a c P t=1) : won a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  intro h
  exact (recursion.mp h).2 ⟨_,(ll _ f t (by omega)).mpr ⟨u,by omega,.inr ⟨q,w,d,p⟩⟩⟩

theorem lowAttack (s : Size a c) (ll : LowLaw a c)
    (f : Frame a c P) (v : ∀ i, c-3≤i → i<a → P (a+i)) (q : P (2*a))
    (b : U a P (c-2)%2=0) (l : a<z) (u : z<a+(c-2)) (p : P z)
    (e : pop P (2*a) (z+a)%2=1) : won a c (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have n : U a (cut a c P z) (c-2)+1=U a P (c-2) := dPop (by omega) (by omega) u p
  apply oneTest (t:=c-2) s ll (f.keep (by omega))
    (survives q (by omega) (by omega)) (survives (fullAt v (by omega) (by omega))
      (by omega) (by omega)) (by omega) (by omega)
  · unfold T
    rw [Gap.add _ (j:=z+a) (by omega) (by omega),
      pop0 (l:=z+a) (by intro i j r t; have := t.2; unfold D at this; omega)]
    rw [popEq (Q:=P) (fun i j r => ⟨fun g => g.1,fun g => survives g (by omega) (by omega)⟩)]
    omega
  have d : H a c (cut a c P z) (c-2)=H a c P (c-2) := cPop (by omega) (by omega)
  rw [d,highCount s v (by omega)]
  omega

theorem Wing.pen (s : Size a c) (ll : LowLaw a c) (h : Wing a c P) :
    won a c (cut a c P (2*a-2)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply oneTest (t:=c-3) s ll (h.toFrame.keep (by omega))
    (survives h.origin (by omega) (by omega)) (survives (fullAt h.high (by omega) (by omega))
      (by omega) (by omega)) (by omega)
  · unfold U; rw [cPop (by omega) (by omega)]; exact h.ub s
  · unfold T; rw [cPop (by omega) (by omega)]; exact h.small s
  have e : H a c (cut a c P (2*a-2)) (c-3)+1=H a c P (c-3) :=
    dPop (by omega) (by omega) (by omega) (fullAt h.high (by omega) (by omega))
  rw [highCount s h.high (by omega)] at e; omega

end
end NearPass.Anchor
