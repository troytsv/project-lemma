import NearLineMiddleRidgeTwoFlatWin
namespace NearPass.Index
open Cliff
open Interval NearRim Band Hall Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1600000


theorem Ridge2.cap (s : Size a c) (f : Ridge2 a c P) (z : Nat) (q : P z) :
    z<3*a ∨ z=3*a+k a c+1 := by
  have :=s.width
  by_cases t : z<3*a
  · exact .inl t
  exact .inr ((f.rest _ (by omega)).mp q)

theorem Ridge2.parity (s : Size a c) (f : Ridge2 a c P) (l : 3≤i) (v : i<c-3) (o : i%2=1) :
    pop P (2*a+k a c+i) (3*a)%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have d : pop P (2*a+k a c+i) (3*a-4)%2=0 :=(f.shifted.sub (by omega) (Nat.le_refl _) (by omega)).even (by omega)
  rw [Gap.add _ (j:=3*a-4) (by omega) (by omega),Gap.add _ (l:=3*a-4) (j:=3*a-2) (by omega) (by omega),
    popSingle (l:=3*a-4) (r:=3*a-2) (by omega) (by omega) f.z (by
      intro z l h p;have n : z≠3*a-4:=fun e=>f.none (e ▸ p);omega),
    popSingle (l:=3*a-2) (r:=3*a) (by omega) (by omega) f.x (by
      intro z l h p;have n : z≠3*a-2:=fun e=>f.y (e ▸ p);omega)]
  omega

theorem Ridge2.farEven (s : Size a c) (f : Ridge2 a c P) : F a c P%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.parity s (i:=3) (by omega) (by omega) rfl
  unfold F;rw [Gap.add _ (j:=2*a+k a c+3) (by omega) (by omega),
    Gap.add _ (r:=2*a+k a c+3) (j:=2*a+k a c+2) (by omega) (by omega),
    pop0 (l:=2*a+k a c+2) (r:=2*a+k a c+3) (by
      intro z l h p;exact f.two (by rwa [show 2*a+k a c+2=z by omega])),
    popfull (l:=2*a+k a c) (r:=2*a+k a c+2) (by
      intro z l h;by_cases e : z=2*a+k a c
      · exact e.symm ▸ f.start
      rw [show z=2*a+k a c+1 by omega];exact f.one)]
  omega

theorem Ridge2.lowOdd (s : Size a c) (sw : Hinge.GuardedLaw a c) (f : Ridge2 a c P)
    (l : 3≤i) (v : i<c-2) (o : i%2=1) : ¬goodAt a c off P (a+i) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  by_cases e : i=c-3
  · subst i
    have q:=f.row (a+(c-1)) (by omega) (by omega)
    refine refute (y:=a+(c-1)) ⟨survives q (by omega) (by omega),?_⟩
    change Loss a c off (duo a c P (a+(c-3)) (a+(c-1)))
    apply triExact s (duoFrame f.toFrame (by omega) (by omega)) (.inr rfl)
    · intro z j u;rw [duoBefore (by omega) (by omega),and_iff_right (f.row _ j u)]
    intro z j
    rw [duoEq]
    by_cases h : z<2*a+k a c
    · rw [f.left _ j h];unfold D;omega
    exact iff_of_false (fun p=>by have :=f.cap s _ p.1;unfold D at p;omega) (by omega)
  have head : Single.Head a c P :=⟨f.toFrame,f.row,fun z l h=>f.left z l (by omega),f.high⟩
  apply head.lowB s sw l v o _ (.inr f.y)
  intro b
  have g := Two.clip s (by omega) (by omega) (f.row (a+i) (by omega) (by omega))
  rw [(g.counts' s).2.1] at b
  have n:=f.parity s l (by omega) o
  unfold Two.V at b;omega

#print axioms Ridge2.lowOdd
end
end NearPass.Index
