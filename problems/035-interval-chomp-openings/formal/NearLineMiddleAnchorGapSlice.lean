import NearLineMiddleAnchorGapHollow
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Slice (a c h y : Nat) (P : Board) extends Frame a c P where
  lo : 3≤h
  top : h≤c-5
  mid : c-2≤y
  limit : y≤k a c+h
  cols : ∀ z,a≤z → z<2*a → (P z ↔ z≠a+h ∧ z≠a+y ∧ z≠2*a-2)
  zero : P (2*a)
  one : ¬P (2*a+1)
  two : P (2*a+2)
  bound : ∀ z,P z → z<2*a+h
  eb : above a P%2=0
  ec : T a P a%2=0
  rb : Ribbon P (2*a+3) (2*a+h)

theorem Hollow.trim (s : Size a c) (f : Hollow a c r P)
    (u : 3≤h) (b : h≤c-5) (d : c-2≤y) (t : y≤k a c+h)
    (e : T a P h%2=0) : Slice a c h y (duo a c P (a+h) (a+y)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let Q := duo a c P (a+h) (a+y)
  have trunc : ∀ z,2*a≤z → (Q z ↔ P z ∧ z<2*a+h) := by
    intro z l; unfold Q;rw [duoEq];apply and_congr_right;intro p;have := f.roof _ p;unfold D;omega
  have eb : above a Q+2=above a P := duoCount
    (f.get (by omega) (by omega) (by omega)) (f.get (by omega) (by omega) (by omega)) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := f.eb s
  change Slice a c h y Q
  refine ⟨duoFrame f.toFrame (by omega) (by omega),u,b,d,t,?_,
    (trunc _ (by omega)).mpr ⟨f.origin,by omega⟩,fun p=>f.one p.1.1,
    (trunc _ (by omega)).mpr ⟨f.two,by omega⟩,?_,by omega,?_,?_⟩
  · intro z l v;unfold Q;rw [duoBefore (by omega) (by omega),f.row z l v];omega
  · intro z p;by_cases j : z<2*a
    · omega
    exact ((trunc _ (by omega)).mp p).2
  · unfold T;rw [Gap.add _ (j:=2*a+h) (by omega) (by omega),
      pop0 (l:=2*a+h) (fun z l _ q=>by have := ((trunc _ (by omega)).mp q).2;omega),
      popEq (Q:=P) (fun z l v=>(trunc _ l).trans (and_iff_left v)),Nat.add_zero]
    exact e
  have n := f.beg; unfold T at e n
  rw [Gap.add _ (j:=2*a+3) (by omega) (by omega)] at e
  exact ((f.wave.rb s).keep (i:=2*a+h) (by omega) (by omega)).byEq
    (fun z l v=>(trunc _ (by omega)).trans (and_iff_left v))

theorem Slice.branch (s : Size a c) (f : Slice a c h y P)
    (g : y≠k a c+1) : Branch a c h P ∧
    H a c P 2 + (if k a c+2≤y then 1 else 0) = c-4 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo;have := f.top;have := f.mid;have := f.limit
  have cnt : H a c P 2 + (if k a c+2≤y then 1 else 0) = c-4 := by
    unfold H;split
    · have n : pop P (a+k a c+2) (2*a-2)+1=2*a-2-(a+k a c+2) :=
        Spine.missingCount (i:=a+y) (by omega) (by omega) (by
          intro z b u; rw [f.cols _ (by omega) (by omega)]; omega)
      rw [Gap.add _ (j:=2*a-2) (by omega) (by omega),
        popSingle (l:=2*a-2) (by omega) (by omega)
        (show P (2*a-1) from (f.cols _ (by omega) (by omega)).mpr (by omega))
        (by intro z b u p; have := (f.cols _ (by omega) u).mp p; omega)]
      omega
    have n : pop P (a+k a c+2) (2*a)+1=2*a-(a+k a c+2) :=
      Spine.missingCount (i:=2*a-2) (by omega) (by omega)
        (by intro z b u; rw [f.cols _ (by omega) u]; omega)
    omega
  refine ⟨⟨f.toFrame,f.lo,by omega,?_,f.eb,f.zero,f.one,f.two,f.ec,f.bound,
    (f.cols _ (by omega) (by omega)).mpr (by omega),
    fun p=>((f.cols _ (by omega) (by omega)).mp p).2.2 rfl,
    (f.cols _ (by omega) (by omega)).mpr (by omega),(f.cols _ (by omega) (by omega)).mpr (by omega),
    fun _=>by split at cnt <;>omega,fun _=>by omega,?_⟩,cnt⟩
  · intro i v;rw [f.cols _ (by omega) (by omega)];omega
  intro j;exact (f.cols _ (by omega) (by omega)).mpr (by split at cnt <;> omega)

theorem Slice.dart (s : Size a c) (f : Slice a c h y P) (x : w=2 ∨ w=h) :
    Dart a c w P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo;have := f.top
  refine ⟨2,by omega,by omega,f.two,?_⟩
  intro Q m;refine ⟨?_,x.elim Or.inl (fun t=>.inr (.inl (fun p=>by
    have := f.bound _ ((m _ (by omega) (by omega)).mp p).1;omega)))⟩
  apply Ribbon.join (i:=2*a+3) _ _ (by omega) (by omega)
  · apply Ribbon.empty
    intro z l u p
    obtain ⟨q,n⟩ := (m _ l (by omega)).mp p
    exact f.one (by rwa [show 2*a+1=z by omega])
  apply Ribbon.join (i:=2*a+h) _ _ (by omega) (by omega)
  · exact f.rb.byEq (fun z l u=>(m _ (by omega) (by omega)).trans (and_iff_left (by omega)))
  exact Ribbon.empty (fun z l v q=>by have := f.bound _ ((m _ (by omega) v).mp q).1;omega)
end
end NearPass.Anchor.Gap
