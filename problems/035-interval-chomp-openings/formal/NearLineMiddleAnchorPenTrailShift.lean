import NearLineMiddleAnchorPenTrailShort
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Regular.shift (s : Size a c) (f : Regular a c l t P) (d : 2<t)
    (empty : ∀ i, 0<i → i<l → ¬P (2*a+i))
    (one : WSpan a c t P 1%2=0) (h : ∀ x, 0<x → x<t → x%2=0 → WSpan a c t P x%2=1) :
    Alt a c (t-2) (duo a c P (a+(k a c+t)) (a+(k a c+(t-1)))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  have n : P (2*a+k a c+1) := by
    have e := h 2 (by omega) d rfl
    apply Classical.byContradiction; intro q
    unfold WSpan at one e
    rw [Gap.add _ (j:=2*a+k a c+2) (by omega) (by omega),
      pop0 (r:=2*a+k a c+2) (by intro z l u p;exact q (by rwa [show 2*a+k a c+1=z by omega]))] at one
    omega
  have tip : P (2*a+k a c+(t-2)) := by
    have e := h (t-2) (by omega) (by omega) (by omega)
    unfold WSpan at e
    obtain ⟨z,b,v,p,_⟩ := popMin (show pop P (2*a+k a c+(t-2)) (2*a+k a c+t)≠0 by omega)
    by_cases r : z=2*a+k a c+(t-2)
    · rwa [←r]
    rw [show 2*a+k a c+(t-2)=2*a+k a c+t-2 by omega]
    exact f.guard n (by rwa [show 2*a+k a c+t-1=z by omega])
  let Q := duo a c P (a+(k a c+t)) (a+(k a c+(t-1)))
  change Alt a c (t-2) Q
  have same : ∀ z, 2*a≤z → z≤2*a+k a c+(t-2) → (Q z ↔ P z) :=
    fun z l u => duoSame (by omega) (by omega) (by omega) (by omega)
  have clean := f.toTrail.clean empty
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),by omega,by omega,by omega,rfl,
    by omega,by omega,?_,?_,(same _ (by omega) (by omega)).mpr f.origin,?_,?_,
    (clean.sub (Nat.le_refl _) (by omega) rfl).byEq (by omega)
      (fun z j u => same _ (by omega) (by omega))⟩,
    ?_,?_,(same _ (by omega) (by omega)).mpr n,(same _ (by omega) (by omega)).mpr tip,?_⟩
  · intro z l u;unfold Q; rw [duoBefore (by omega) (by omega),f.row _ l u];omega
  · intro z p; have := f.bound z p.1.1; have := p.2;unfold D at this;omega
  · intro p; by_cases x : l=1
    · subst l;exact f.gap p.1.1
    exact empty 1 (by omega) (by omega) p.1.1
  · intro i j u;omega
  · rw [same _ (by omega) (by omega),same _ (by omega) (by omega)]
    exact clean _ (by omega) (by omega) (by omega)
  · have u := f.tail;unfold WSpan at one
    rw [Gap.add _ (j:=2*a+k a c+1) (by omega) (by omega)] at u
    have z := (clean.sub (i:=2*a+(t-2)) (j:=2*a+t) (by omega) (by omega) (by omega)).even (by omega)
    rw [popEq (Q:=P) (fun z l r => same _ (by omega) (by omega)),
      Gap.add _ (j:=2*a+t) (by omega) (by omega)]
    omega
  intro i b v o
  rw [same _ (by omega) (by omega),same _ (by omega) (by omega)]
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a+k a c≤i by omega)
  have m := h x (by omega) (by omega) (by omega)
  have w := h (x+2) (by omega) (by omega) (by omega)
  unfold WSpan at m w
  rw [Gap.add _ (j:=2*a+k a c+(x+2)) (by omega) (by omega),
    show 2*a+k a c+(x+2)=2*a+k a c+x+1+1 by omega,
    pop,ite_eq_left (show 2*a+k a c+x≤2*a+k a c+x+1 by omega),
    pop,ite_eq_left (Nat.le_refl _),pop0 (l:=2*a+k a c+x) (r:=2*a+k a c+x) (by intros;omega)] at m
  rw [show 2*a+k a c+(x+2)=2*a+k a c+x+1+1 by omega] at w
  constructor
  · intro g; apply Classical.byContradiction; intro no;rw [bit1 g,bit0 no] at m;omega
  intro g; apply Classical.byContradiction; intro no;rw [bit0 no,bit1 g] at m;omega

end
end NearPass.Anchor.Pen
