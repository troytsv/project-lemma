import NearLineMiddleAnchorPenBandExit
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Shell.moveB (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : Shell a c l P) (offD : P (3*a-3) → ∀ z,P z → z<3*a-2)
    (b : a≤z) (u : z<2*a) (p : P z) : won a c (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  by_cases e : z=a
  · subst z
    have m : above a (cut a c P a)+1=above a P := dPop (by omega) (by omega) (by omega) p
    have := f.eb s
    exact farOdd s ll hl (f.toFrame.keep (by omega)) (by omega)
      (fun z q => by have := q.2;unfold D at this;omega)
      (fun z q g => by have := q.2;unfold D at this;omega)
  by_cases k' : z=2*a-1
  · subst z;exact f.finalB s ll hl tl ol offD
  have d := (f.row b u).mp p
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le b
  by_cases l : i<c-3
  · exact f.early s ll hl hh sl tl ol (by omega) l p
  by_cases w : i=c-3
  · subst i;exact f.boundary s ll hl hh
  exact f.high s ll hl hh sl tl ol (by omega) (by omega)

theorem Shell.earlyC (s : Size a c) (ll : LowLaw a c) (f : Shell a c l P)
    (b : 2*a<z) (v : z<2*a+(c-3)) (p : P z) : won a c (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  let Q := cut a c P z
  have m : U a Q (c-3)=c-3 := by
    unfold U; rw [popfull (fun z b u=>survives (f.get b (by omega) (by omega))
      (by omega) (by omega))];omega
  have n : T a Q (c-3)+1=T a P (c-3) := dPop (by omega) (by omega) v p
  have t : T a P (c-3)+1=2*a+(c-3)-2*a :=
    Spine.missingCount (i:=2*a+l) (by omega) (by omega) (fun _ l r=>f.atC l r)
  have j : Q (2*a-1) := survives (f.get (by omega) (by omega) (by omega)) (by omega) (by omega)
  have h := singleton s (t:=c-3) (by omega) j
    (fun z b v q => by have := (f.row (by omega) (by omega)).mp q.1;omega)
  have g : goodAt a c off Q (c-3) :=
    (ll Q (f.toFrame.keep (by omega)) _ (by omega)).mpr
      ⟨by omega,by omega,.inr ⟨survives ((f.atC (by omega) (by omega)).mpr (by omega))
        (by omega) (by omega),by omega,h,j⟩⟩
  exact done g.1 g.2

theorem Shell.origin (s : Size a c) (f : Shell a c l P)
    (n : 0<x) (v : x<c-3) (d : x≠l) (bound : ∀ z, P z → 3*a≤z → z<3*a+k a c+x) :
    Rows a c (duo a c P (2*a) (2*a+x)) ∧
    above a (duo a c P (2*a) (2*a+x))%2=0 ∧ T a (duo a c P (2*a) (2*a+x)) a%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  let Q := duo a c P (2*a) (2*a+x)
  have m : above a Q=above a P := popEq (fun z b u=>duoSame (by omega) (by omega) (by omega) (by omega))
  have n' : T a Q a+2=T a P a := duoCount ((f.front 0 (by omega)).mpr (by omega))
    ((f.front _ v).mpr d) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := f.eb s; have := f.ec s
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),?_,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.get (by omega) (by omega) (by omega)),
    fun p => p.1.2 (.inl rfl)⟩,by change above a Q%2=0;omega,by change T a Q a%2=0;omega⟩
  intro z p
  by_cases h : z<3*a
  · exact h
  have := bound z p.1.1 (by omega);have := f.bound z p.1.1;have := p.2;unfold D at this;omega

theorem Shell.first (s : Size a c) (tl : TwoRowsLaw a c) (f : Shell a c l P)
    (n : 0<x) (v : x<c-3) (d : x≠l) (x2 : 1<x) (side : l=1 → x=2)
    (bound : ∀ z, P z → 3*a≤z → z<3*a+k a c+x) : won a c (cut a c P (2*a)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  have p := (f.front x v).mpr d
  apply done (survives p (by omega) (by omega))
  obtain ⟨g,q,m⟩ := f.origin s n v d bound
  apply (tl g).mpr
  obtain ⟨b,o,u,e⟩ : ∃ b, b%2=1 ∧ b<c-3 ∧ (∀ i,i<b → i=0 ∨ i=l ∨ i=x) ∧ b≠l ∧ b≠x := by
    by_cases k : l=1
    · exact ⟨3,by omega,by omega,by intro i j;have := side k;omega,by omega,by have := side k; omega⟩
    exact ⟨1,rfl,by omega,by intros;omega,by omega,by omega⟩
  apply Two.oddMin q m _ o
  refine ⟨⟨by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    ((f.front _ u).mpr e.2.1)⟩,?_⟩
  intro i p
  apply Nat.le_of_not_gt;intro h
  have := ((duoBefore (by omega) (by omega)).mp p.2)
  have := (f.front i (by omega)).mp this.1; have := e.1 i h;omega

end
end NearPass.Anchor.Pen
