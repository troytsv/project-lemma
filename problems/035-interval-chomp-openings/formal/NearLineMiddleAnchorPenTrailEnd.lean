import NearLineMiddleAnchorPenTrailBasics
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

def WSpan (a c t : Nat) (P : Board) (x : Nat) := pop P (2*a+k a c+x) (2*a+k a c+t)

theorem Trail.endF (s : Size a c) (f : Trail a c l t P) (d : x≤t) :
    F a c (duo a c P (a+x) (a+(k a c+t)))=WSpan a c t P x := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  unfold F WSpan
  rw [Gap.add _ (j:=2*a+k a c+x) (by omega) (by omega),
    pop0 (r:=2*a+k a c+x) (by intro z l u p; have := p.1.2; unfold D at this; omega),Nat.zero_add,
    Gap.add _ (j:=2*a+k a c+t) (by omega) (by omega),
    pop0 (l:=2*a+k a c+t) (by intro z l u p; have := p.2; unfold D at this; omega),Nat.add_zero]
  apply popEq; intro z l r; rw [duoEq]; exact and_iff_left (by  unfold D;omega)

theorem Trail.endOdd (s : Size a c) (ol : OriginLaw a c) (f : Trail a c l t P)
    (e : WSpan a c t P 1%2=1) : won a c (cut a c P (a+(k a c+t))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  have p := f.get s (z:=a+1) (by omega) (by omega)
  have q := f.get s (z:=a+(k a c+t)) (by omega) (by omega)
  apply done (survives p (by omega) (by omega))
  let Q := duo a c P (a+1) (a+(k a c+t))
  change Loss a c off (duo a c P (a+(k a c+t)) (a+1))
  rw [swapped]
  change Loss a c off Q
  have n : above a Q+2=above a P := duoCount p q (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) c
  have := f.eb s
  refine ol.odd (b:=2) ⟨duoFrame f.toFrame (by omega) (by omega),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.get s (by omega) (by omega)),
    fun p => f.last s p.1.1,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.origin,
    fun z p => f.roof s _ p.1.1,
    fun z p d => by have := p.1.2;unfold D at this; omega⟩ (by omega)
    (by unfold Q;rw [f.endF s (by omega)]; exact e) ⟨?_,?_⟩ rfl
  · exact survives ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      (f.get s (by omega) (by omega))) (by omega) (by omega)
  intro i j p;have := p.2;have := p.1.1.2;unfold D at *;omega

theorem Trail.clean (f : Trail a c l t P)
    (empty : ∀ i, 0<i → i<l → ¬P (2*a+i)) :
    pairs P (2*a+2) (2*a+t) := by
  have := f.odd
  intro i b r n
  by_cases z : 2*a+(l+1)≤i
  · exact f.post _ z r (by omega)
  have g : ∀ z, 2*a<z → z≤2*a+l → ¬P z := by
    intro z b u p
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    by_cases m : j=l
    · subst j; exact f.gap p
    exact empty _ (by omega) (by omega) p
  exact iff_of_false (g _ (by omega) (by omega)) (g _ (by omega) (by omega))

theorem Trail.endEven (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (f : Trail a c l t P)
    (empty : ∀ i, 0<i → i<l → ¬P (2*a+i))
    (d : 0<x) (u : x<t) (o : x%2=0) (e : WSpan a c t P x%2=0) :
    won a c (cut a c P (a+(k a c+t))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  have p := f.get s (z:=a+x) (by omega) (by omega)
  have one : ¬P (2*a+1) := by
    by_cases b : l=1
    · subst l;exact f.gap
    exact empty _ (by omega) (by omega)
  have n : T a P x%2=1 := by
    have m := ((f.clean empty).sub (j:=2*a+x) (Nat.le_refl _) (by omega) rfl).even (by omega)
    unfold T;rw [firstBit f.origin (by omega),Gap.add _ (j:=2*a+2) (by omega) (by omega),
      pop0 (l:=2*a+1) (fun z l r p => one (by rwa [show 2*a+1=z by omega]))]
    omega
  apply done (survives p (by omega) (by omega))
  change Loss a c off (duo a c P (a+(k a c+t)) (a+x))
  rw [swapped]
  exact ret s ll hl tl ol (f.back s (w:=x+1) (b:=1) d (by omega) (by omega) (by omega)
    n (.inr ⟨rfl,o,u,rfl⟩) (.inr ⟨rfl,by omega,one⟩)
    (by rw [f.endF s (by omega)]; exact e))

end
end NearPass.Anchor.Pen
