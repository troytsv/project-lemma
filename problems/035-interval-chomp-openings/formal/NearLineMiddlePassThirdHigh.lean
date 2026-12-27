import NearLineMiddlePassThirdOdd
namespace NearPass.Index
open Interval NearRim Band Hall Apex
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

theorem Three.short (s : Size a c) (f : Three a c P)
    (l : c-2≤t) (r : t<a-1)
    (d : t<k a c+2 ∧ y=2*a-2 ∧ i=c-3 ∨ k a c+2≤t ∧ y=a+(c-3) ∧ i=c-2) :
    Index.Quiet a c P (a+t) := by
  have := s.width;have := s.offset;have := s.odd;have := s.even
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (a+t) y
  have b : above a Q+2=above a P := duoCount
    (f.hit (by omega) (by omega) (by omega)) (f.hit (by omega) (by omega) (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have w : ∀ z, a≤z → z<2*a → (Q z ↔ z≠a+3 ∧ z≠a+t ∧ z≠y) := by
    intro z j u;unfold Q;rw [duoBefore (by omega) (by omega),f.row _ j u]
  have h := f.bEven s
  have u : U a Q i%2=0 := by
    rcases d with ⟨h,e,n⟩|⟨h,e,n⟩
    · have g := cutCount (P:=Q) (l:=a) (r:=a+i) (x:=a+3) (by omega) (by omega)
        (by intro z j b;rw [w _ j (by omega)];omega)
      unfold U;omega
    have p : U a (cut a c P (a+t)) i=U a P i := cPop (by omega) (by omega)
    have m : U a Q i+1=U a (cut a c P (a+t)) i :=
      dPop (by omega) (by omega) (by omega) (survives (f.hit (by omega) (by omega) (by omega)) (by omega) (by omega))
    subst i;have := f.uOdd s;omega
  have m : H a c Q 2%2=0 := by
    rcases d with ⟨j,e,n⟩|⟨j,e,n⟩
    · have g := cutCount (P:=Q) (l:=a+k a c+2) (r:=2*a) (x:=y) (by omega) (by omega)
        (by intro z j b;rw [w _ (by omega) b];omega)
      unfold H;omega
    have g := cutCount (P:=Q) (l:=a+k a c+2) (r:=2*a) (x:=a+t) (by omega) (by omega)
      (by intro z j b;rw [w _ (by omega) b];omega)
    unfold H;omega
  have last : Q (2*a-1) := (w _ (by omega) (by omega)).mpr (by omega)
  have tail : H a c Q i=1 := popSingle (by omega) (by omega) last (by
    intro z j b p;have := (w _ (by omega) b).mp p;omega)
  refine refute (y:=y) ⟨survives (f.hit (by omega) (by omega) (by omega)) (by omega) (by omega),?_⟩
  apply (Table.shortRule s).two (P:=Q) _ (by omega)
    ((w _ (by omega) (by omega)).mpr (by omega)) last m (by omega) (by omega) tail u
  refine ⟨duoFrame f.toFrame (by omega) (by omega),
    (w _ (by omega) (by omega)).mpr (by omega),
    (w _ (by omega) (by omega)).mpr (by omega),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.zero,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.two,?_⟩
  intro z p j;have := f.fieldC _ j p.1.1;have := p.1.2;have := p.2;unfold D at *;omega

end
end NearPass.Index
