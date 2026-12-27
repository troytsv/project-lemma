import NearLineMiddleAnchorGapWideEven
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Hot.finalFar (s : Size a c) (f : Hot a c h y t P)
    (l : 2*a+k a c≤z) (_p : P z)
    (last : ∀ x,2*a+k a c≤x → P x → x=z) :
    Cool a c y (duo a c P z (a+(h-1))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  let Q := duo a c P z (a+(h-1))
  have roof : ∀ i,Q i → i<2*a+(h-1) := by
    intro i q
    by_cases d : 2*a+k a c≤i
    · exact False.elim (q.1.2 (.inl (last i d q.1.1).symm))
    have w:=q.2;unfold D at w;omega
  have cp : ∀ i,i<2*a+(h-1) → i≠a+(h-1) → (Q i ↔ P i) :=
    fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),by omega,by omega,f.even,?_,?_,
    fun q=>f.last q.1.1,(cp _ (by omega) (by omega)).mpr (f.prefixB 0 (by omega)),
    (cp _ (by omega) (by omega)).mpr (f.prefixB 1 (by omega)),
    (cp _ (by omega) (by omega)).mpr f.pre.1,(cp _ (by omega) (by omega)).mpr f.pre.2,
    fun q=>f.second q.1.1,(cp _ (by omega) (by omega)).mpr f.edge,?_,
    f.endB.byEq (by omega) (fun _ _ _=>cp _ (by omega) (by omega)),
    (cp _ (by omega) (by omega)).mpr f.c0,(cp _ (by omega) (by omega)).mpr f.c1,?_,
    fun i q=>by have := roof i q;omega⟩
  · have q : cut a c P z (a+(h-1)) := survives (f.prefixB _ (by omega)) (by omega) (by omega)
    have n : above a (duo a c P z (a+(h-1)))+1=above a (cut a c P z) :=
      dPop (by omega) (by omega) (by omega) q
    have m : above a (cut a c P z)=above a P := cPop (by omega) (by omega)
    omega
  · unfold H;rw [popEq (Q:=P) (fun _ _ _=>cp _ (by omega) (by omega))];exact f.high
  · apply f.fill s
    intro i d v;rw [duoBefore (by omega) (by omega),and_iff_right (show i≠z by omega)]
  intro i d v e
  by_cases m : i<2*a+(h-1)
  · change Q i ↔ Q (i+1)
    rw [cp _ (by omega) (by omega),cp _ (by omega) (by omega)]
    exact f.cp _ d m e
  exact iff_of_false (fun q=>by have := roof _ q;omega) (fun q=>by have := roof _ q;omega)
end
end NearPass.Anchor.Gap
