import NearLineMiddleAnchorPenWide
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Fork (a c l m y : Nat) (P : Board) extends Frame a c P where
  lo : 0<l
  hi : l<c-3
  odd : l%2=1
  width : m=c-2 ∨ m=c-1
  le : m<y
  max : y≤a-3
  mode : y<2*(c-1) ∨ y=a-3 ∨ l=c-5
  cols : ∀ i, a≤i → i<2*a → (P i ↔ i≠a+m ∧ i≠a+y ∧ i≠2*a-2)
  row : ∀ z, 2*a≤z → (P z ↔ z<2*a+(if m=c-1 then c-1 else c-3) ∧ z≠2*a+l)

theorem Fork.yes (f : Fork a c l m y P)
    (b : a≤i) (u : i<2*a) (n : i≠a+m) (g : i≠a+y) (p : i≠2*a-2) : P i :=
  (f.cols _ b u).mpr ⟨n,g,p⟩

theorem Fork.last (s : Size a c) (f : Fork a c l m y P) : P (2*a-1) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo; have := f.hi; have := f.odd; have := f.width; have := f.le; have := f.max; have := f.mode
  exact f.yes (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Fork.prefixB (s : Size a c) (f : Fork a c l m y P) (w : i≤c-2) : U a P i=i := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo; have := f.hi; have := f.odd; have := f.width; have := f.le; have := f.max; have := f.mode
  unfold U; rw [popfull (fun z l u => f.yes l (by omega) (by omega) (by omega) (by omega))]
  omega

theorem Fork.evenB (s : Size a c) (f : Fork a c l m y P) : above a P%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo; have := f.hi; have := f.odd; have := f.width; have := f.le; have := f.max; have := f.mode
  have g : pop P a (a+y) +1=a+y-a := Spine.missingCount (i:=a+m) (by omega)
    (by omega) (by intro z l u; rw [f.cols _ l (by omega)]; omega)
  have j : pop P (a+y) (2*a-2)+1=2*a-2-(a+y) := Spine.missingCount (i:=a+y) (by omega)
    (by omega) (by intro z l u; rw [f.cols _ (by omega) (by omega)]; omega)
  unfold above
  rw [Gap.add _ (j:=a+y) (by omega) (by omega),Gap.add _ (l:=a+y) (j:=2*a-2)
    (by omega) (by omega),popSingle (l:=2*a-2) (by omega) (by omega) (f.last s)
      (by intro z b u p; have := (f.cols _ (by omega) u).mp p; omega)]
  omega

theorem Fork.evenC (s : Size a c) (f : Fork a c l m y P) : T a P a%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo; have := f.hi; have := f.odd; have := f.width; have := f.le; have := f.max; have := f.mode
  let n := if m=c-1 then c-1 else c-3
  have : n=c-1 ∨ n=c-3 := by unfold n;split <;> omega
  have e : pop P (2*a) (2*a+n)+1=2*a+n-2*a :=
    Spine.missingCount (i:=2*a+l) (by omega) (by omega) (by
      intro z j w; rw [f.row _ j]; exact and_iff_right w)
  unfold T
  rw [Gap.add _ (j:=2*a+n) (by omega) (by omega),pop0 (l:=2*a+n) (by
    intro z l u p; have := (f.row _ (by omega)).mp p; unfold n at l; omega)]
  omega

theorem Fork.count (s : Size a c) (f : Fork a c l m y P) :
    H a c P 2+1+(if k a c+2≤y then 1 else 0)=c-3 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo; have := f.hi; have := f.odd; have := f.width; have := f.le; have := f.max; have := f.mode
  unfold H
  split
  · have g : pop P (a+k a c+2) (2*a-2)+1=2*a-2-(a+k a c+2) :=
      Spine.missingCount (i:=a+y) (by omega) (by omega)
        (by intro z l u; rw [f.cols _ (by omega) (by omega)]; omega)
    rw [Gap.add _ (j:=2*a-2) (by omega) (by omega),
      popSingle (l:=2*a-2) (by omega) (by omega) (f.last s)
        (by intro z b u p; have := (f.cols _ (by omega) u).mp p; omega)]
    omega
  have g : pop P (a+k a c+2) (2*a)+1=2*a-(a+k a c+2) :=
    Spine.missingCount (i:=2*a-2) (by omega) (by omega)
      (by intro z l u; rw [f.cols _ (by omega) (by omega)]; omega)
  omega

theorem Fork.quiet (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Fork a c l m y P) : AFree a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo; have := f.hi; have := f.odd; have := f.width; have := f.le; have := f.max; have := f.mode
  apply LowC.aQuiet s ll hl f.toFrame (f.yes (by omega) (by omega) (by omega) (by omega) (by omega))
  intro x u n b
  have d : c-4≤x := by
    by_cases e : c-4≤x
    · exact e
    have p := f.yes (i:=2*a-3) (by omega) (by omega) (by omega)
    by_cases h : 2*a-3=a+y
    · have := LowC.oneAt (f.last s) (l:=a+k a c+x) (r:=2*a) (by omega) (by omega)
        (by omega) (by omega) n (f.yes (i:=2*a-4) (by omega) (by omega) (by omega) (by omega) (by omega))
      omega
    have := LowC.oneAt (f.last s) (l:=a+k a c+x) (r:=2*a) (by omega) (by omega)
      (by omega) (by omega) n (p h (by omega))
    omega
  by_cases e : x=c-3
  · subst x
    have g : T a P (c-3)+1=2*a+(c-3)-2*a :=
      Spine.missingCount (i:=2*a+l) (by omega) (by omega)
        (by intro z j w; rw [f.row _ j]; split <;> omega)
    exact .inr (by omega)
  exact .inl (by rw [f.prefixB s (by omega)]; omega)

end
end NearPass.Anchor.Pen
