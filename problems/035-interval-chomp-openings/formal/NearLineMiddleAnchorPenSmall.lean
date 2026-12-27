import NearLineMiddleAnchorPenCorner
import NearLineMiddleAnchorPenGap
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Small (a c l m y : Nat) (P : Board) extends Frame a c P where
  lo : 0<l
  hi : l<m
  odd : l%2=1
  width : m%2=1
  le : m≤c-5
  max : y≤k a c+m
  mode : y=c-4 ∨ c-2≤y
  cols : ∀ i, a≤i → i<2*a → (P i ↔ i≠a+m ∧ i≠a+y ∧ i≠2*a-2)
  row : ∀ z, 2*a≤z → (P z ↔ z<2*a+m ∧ z≠2*a+l)

theorem Small.yes (f : Small a c l m y P)
    (b : a≤i) (u : i<2*a) (n : i≠a+m) (g : i≠a+y) (p : i≠2*a-2) : P i :=
  (f.cols _ b u).mpr ⟨n,g,p⟩

theorem Small.last (s : Size a c) (f : Small a c l m y P) : P (2*a-1) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo; have := f.hi; have := f.odd; have := f.width; have := f.le; have := f.max; have := f.mode
  exact f.yes (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Small.prefixB (s : Size a c) (f : Small a c l m y P) (w : i≤c-2) : U a P i+(if m<i then 1 else 0)+(if y<i then 1 else 0)=i := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo; have := f.hi; have := f.odd; have := f.width; have := f.le; have := f.max; have := f.mode
  unfold U
  by_cases d : y<i
  · have j : pop P a (a+y)+1=a+y-a := Spine.missingCount (i:=a+m) (by omega) (by omega)
      (by intro z l u; rw [f.cols _ l (by omega)]; omega)
    have v : pop P (a+y) (a+i)+1=a+i-(a+y) := Spine.missingCount (i:=a+y) (by omega)
      (by omega) (by intro z l u; rw [f.cols _ (by omega) (by omega)]; omega)
    rw [Gap.add _ (j:=a+y) (by omega) (by omega)]
    split <;> omega
  rw [ite_eq_right d]
  split
  · have j : pop P a (a+i)+1=a+i-a := Spine.missingCount (i:=a+m) (by omega) (by omega)
      (by intro z l u; rw [f.cols _ l (by omega)]; omega)
    omega
  rw [popfull (fun z j u => f.yes j (by omega) (by omega) (by omega) (by omega))]
  omega

theorem Small.evenB (s : Size a c) (f : Small a c l m y P) : above a P%2=0 := by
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

theorem Small.evenC (s : Size a c) (f : Small a c l m y P) : T a P a%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo; have := f.hi; have := f.odd; have := f.width; have := f.le; have := f.max; have := f.mode
  let n := m
  have : n=m := rfl
  have e : pop P (2*a) (2*a+n)+1=2*a+n-2*a :=
    Spine.missingCount (i:=2*a+l) (by omega) (by omega) (by
      intro z j w; rw [f.row _ j]; exact and_iff_right w)
  unfold T
  rw [Gap.add _ (j:=2*a+n) (by omega) (by omega),pop0 (l:=2*a+n) (by
    intro z l u p; have := (f.row _ (by omega)).mp p; unfold n at l; omega)]
  omega

theorem Small.count (s : Size a c) (f : Small a c l m y P) :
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


theorem Small.bnd (s : Size a c) (f : Small a c l m y P) (p : P z) : z<2*a+(c-4) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo; have := f.hi; have := f.odd; have := f.width; have := f.le; have := f.max; have := f.mode
  by_cases b : 2*a≤z
  · have := (f.row z b).mp p; omega
  omega

theorem Small.quiet (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (f : Small a c l m y P) : AFree a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo; have := f.hi; have := f.odd; have := f.width; have := f.le; have := f.max; have := f.mode
  apply LowC.aQuiet s ll hl f.toFrame (f.yes (by omega) (by omega) (by omega) (by omega) (by omega))
  intro x u n b
  by_cases d : x<c-3
  · have := LowC.oneAt (f.last s) (l:=a+k a c+x) (r:=2*a) (by omega) (by omega)
      (by omega) (by omega) n (f.yes (i:=2*a-3) (by omega) (by omega) (by omega) (by omega) (by omega))
    omega
  right
  have e := f.evenC s
  unfold T at e
  rw [Gap.add _ (j:=2*a+x) (by omega) (by omega),pop0 (l:=2*a+x)
    (by intro z j _ p; have := f.bnd s p; omega)] at e
  unfold T; omega


end
end NearPass.Anchor.Pen
