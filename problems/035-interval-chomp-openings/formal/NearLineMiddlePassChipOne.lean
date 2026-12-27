import NearLineMiddlePassChipC
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem thirdSingle (s : Size a c) (f : Chip a c (a-4) 4 t false P) :
    Quiet a c P (2*a+1) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (2*a+1) (a+3)
  have g : ∀ z, 2*a≤z → Q z → z=2*a ∨ z=2*a+2 ∨ 2*a+k a c+3≤z ∧ z<3*a := by
    intro z j p
    have : z≠3*a := fun e=>f.deck.origin (e ▸ p.1.1)
    have := p.1.2;have := p.2;unfold D at *;omega
  have m : ∀ z, 2*a+k a c+3≤z → z<3*a → (Q z ↔ z<3*a-4 ∨ z=3*a-1) := by
    intro z j h;unfold Q;rw [duoEq,and_iff_left (by unfold D;omega)]
    by_cases l : z<3*a-3
    · rw [f.fullC _ (by omega) l];omega
    constructor
    · intro p;have : z≠3*a-3 := fun e=>f.deck.blank (e ▸ p)
      have : z≠3*a-2 := fun e=>f.deck.noneY (e ▸ p)
      omega
    intro p;exact (show z=3*a-1 by omega).symm ▸ f.stamp.has .x rfl
  have z := (m _ (by omega) (by omega)).mpr (Or.inr rfl)
  apply refute (y:=a+3)
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  apply thirdLaw s (P:=Q)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),?_,
    ⟨⟨f.before s (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨f.before s (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,z,g,?_⟩
  · intro v j h;unfold Q;rw [duoEq,and_iff_right (f.fullB _ j h)];unfold D;omega
  unfold Anchor.far
  rw [Gap.add _ (j:=2*a+k a c+3) (by omega) (by omega),
    pop0 (l:=2*a+k a c) (by intro v j u p;have := g _ (by omega) p;omega),
    Gap.add _ (l:=2*a+k a c+3) (j:=3*a-4) (by omega) (by omega),
    popfull (l:=2*a+k a c+3) (by intro v j u;exact (m _ j (by omega)).mpr (Or.inl u)),
    popSingle (l:=3*a-4) (by omega) (by omega) z
      (by intro v j u p;have := (m _ (by omega) u).mp p;omega)]
  omega

theorem Chip.fullOne (s : Size a c) (f : Chip a c i 7 t false P) (r : k a c+3≤i) :
    Quiet a c P (2*a+1) := by
  have := s.width;have := s.offset;have := f.hi
  have ke : k a c=a+1-c := rfl
  apply Index.third s (thirdLaw s) f.toFrame f.fullB (f.before s (by omega) (by omega))
    (f.before s (by omega) (by omega)) (h:=2*a+i) (by omega) (by omega) _ (f.stamp.not .o rfl)
  intro z j h
  by_cases v : z<3*a-3
  · exact f.fullC _ (by omega) v
  apply iff_of_true _ (by omega)
  rcases (show z=3*a-3 ∨ z=3*a-2 ∨ z=3*a-1 by omega) with rfl|rfl|rfl
  · exact f.stamp.has .z rfl
  · exact f.stamp.has .y rfl
  exact f.stamp.has .x rfl

theorem Chip.ztOne (s : Size a c) (cl : CoverLaw a c) (f : Chip a c (a-4) 5 t true P) :
    Quiet a c P (2*a+1) := by
  have := s.width;have := s.offset
  have y : Face a c (a-4) 5 (filled a c P) := by
    refine ⟨fill s f.toCore f.limit,fun h=>.inl ((f.top h).mpr rfl),
      f.stamp.preserves (by intro z l u t;unfold filled;exact or_iff_left (by omega)),?_⟩
    unfold E;rw [pop0 (by
      rintro z j h (p|p)
      · have := f.limit _ p;omega
      omega)]
  apply restoreLow (refute (y:=3*a-1) (y.canPair s cl (by unfold k;omega) .x 1
    rfl rfl rfl rfl rfl rfl (by simp [atPoint];omega)).2)
  intro z l h _;unfold D;omega

end
end NearPass.Index
