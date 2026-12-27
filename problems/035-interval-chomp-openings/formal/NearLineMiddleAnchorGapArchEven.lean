import NearLineMiddleAnchorGapArchC
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000


theorem Arching.left (s : Size a c) (f : Arching a c h y t P)
    (j : Nat) (v : j<c-2) (z : j%2=1) (p : P (a+j)) : P (a+(j-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.parity;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  by_cases m : j≤h
  · exact f.prefixB _ (by omega)
  by_cases b : y≤j
  · have n : j≠y := fun u=>f.second (u ▸ p)
    exact f.endB _ (by omega) (by omega)
  have n := f.mid (a+(j-1)) (by omega) (by omega) (by omega)
  rw [show a+(j-1)+1=a+j by omega] at n
  exact n.mpr p

theorem Arching.mate (s : Size a c) (f : Arching a c h y t P) (e : r%2=0)
    (w : ∀ j,j<c-2 → j≠h-1 → (Q (a+j) ↔ P (a+j))) :
    EvenMate a c r Q := by
  refine ⟨fun i=>i-1,?_⟩
  dsimp only
  intro j l u o q
  have := f.low; have := f.odd
  have p := (w j u (by omega)).mp o
  refine ⟨by omega,by omega,by omega,(w (j-1) (by omega) ?_).mpr (f.left s _ u q p),?_⟩
  · intro b;exact f.first (by rw [show h=j by omega];exact p)
  intro i d u _ z n;omega

theorem Arching.evenC (s : Size a c) (pl : ProtectedLaw a c) (f : Arching a c h y t P)
    (l : 2≤i) (u : i<h) (e : i%2=0) (p : P (2*a+i)) :
    won a c (cut a c P (2*a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.parity;have := f.eb;have := f.high
  have := f.odd;have := f.span;have := f.lt
  let Q := duo a c P (2*a+i) (a+(c-1))
  have roof : ∀ z,Q z → z<2*a+h := by
    intro z q
    apply Classical.byContradiction;intro d
    by_cases r : z<2*a+k a c
    · exact f.near _ (by omega) r q.1.1
    have := f.roof s z q.1.1
    have w:=q.2; unfold D at w;omega
  have cp : ∀ z,z<a+(c-1) → (Q z ↔ P z) :=
    fun _ _=>duoSame (by omega) (by omega) (by omega) (by omega)
  have cl : ∀ z,z<2*a+i → 2*a≤z → (Q z ↔ P z) :=
    fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)
  have eb : above a Q%2=0 := by
    have q : cut a c P (2*a+i) (a+(c-1)) := survives f.mB (by omega) (by omega)
    have n : above a Q+1=above a (cut a c P (2*a+i)) :=
      dPop (by omega) (by omega) (by omega) q
    have m : above a (cut a c P (2*a+i))=above a P := cPop (by omega) (by omega)
    omega
  have ec : T a Q a%2=0 := by
    have n : L a c (cut a c P (2*a+i))+1=L a c P :=
      dPop (by omega) (by omega) (by omega) p
    have m : L a c Q=L a c (cut a c P (2*a+i)) := by
      apply popEq
      intro z d r
      refine ⟨And.left,fun q=>survives q (by omega) ?_⟩
      apply Classical.byContradiction;intro w
      exact f.near _ (by omega) r q.1
    have v : F a c Q=0 := pop0 (fun z d _ q=>by have := roof z q;omega)
    have := f.ec s;rw [counts s];omega
  obtain ⟨r,d,b,o,g,n⟩ := firstRowGap ((cl _ (by omega) (by omega)).mpr f.c0)
    (b:=i) (fun q=>q.1.2 (.inl rfl)) e
    (((wholeRow f.c0 f.c1 f.cp).sub (Nat.le_refl _) (by omega) rfl).byEq (by omega)
      (fun _ l u=>cl _ u l))
  apply done (survives (a:=a) (c:=c) (x:=2*a+i) f.mB (by omega) (by omega))
  apply pl.even (P:=Q) (r:=r) (duoFrame f.toFrame (by omega) (by omega))
    (fun z q=>by have := roof z q;omega) d (by omega) o g n ec eb
    (fun q=>False.elim (f.last q.1.1))
  apply f.mate s o
  intro j v _;exact cp _ (by omega)
end
end NearPass.Anchor.Gap
