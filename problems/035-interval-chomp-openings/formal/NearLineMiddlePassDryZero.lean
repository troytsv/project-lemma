import NearLineMiddlePassDry
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem Scar.none (s : Size a c) (f : Scar a c (a-4) P)
    (law : Hinge.GuardedLaw a c) (n : ¬P (3*a-3))
    (y : P (3*a-2) ↔ P (3*a-1)) (o : ¬P (3*a)) : Quiet a c P (2*a+1) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (2*a+1) (2*a+k a c)
  have row : ∀ z, a≤z → z<2*a → Q z := by
    intro z j h;exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.fullB _ j h)
  have col : ∀ z, 2*a≤z → z<3*a-3 → (Q z ↔ z≠2*a+1 ∧ z≠2*a+k a c ∧ z≠3*a-4) := by
    intro z j h;unfold Q;rw [duoBefore (by omega) (by omega),f.fullC _ j h];omega
  have roof : ∀ z, Q z → z<3*a := by
    intro z p
    have : z≠3*a := fun h=>o (h ▸ p.1.1)
    have := p.1.2;have := p.2;unfold D at *;omega
  have e : pairs Q (a+(c-2)) (a+2*(c-1)) :=
    fun _ j h _=>iff_of_true (row _ (by omega) (by omega)) (row _ (by omega) (by omega))
  apply refute (y:=2*a+k a c)
  refine ⟨survives ((f.fullC _ (by omega) (by omega)).mpr (by omega)) (by omega) (by omega),?_⟩
  apply law (P:=Q) (r:=1) _ (Hinge.Neutral.paired s e)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),by omega,rfl,by omega,
    fun _ j=>row _ (by omega) (by omega),
    fun _ j h _=>iff_of_true (row _ (by omega) (by omega)) (row _ (by omega) (by omega)),
    fun _ j h=>row _ (by omega) h,e.even (by omega),fun _ l=>(col _ (by omega) (by omega)).mpr (by omega),
    fun p=>p.1.2 (.inl rfl),?_,by intro z j h;omega,roof,.inr (.inl ?_)⟩
  · intro z j h v;rw [col _ (by omega) (by omega),col _ (by omega) (by omega)];omega
  refine ⟨fun p=>p.2 (.inl rfl),?_,fun p=>by have := (col _ (by omega) (by omega)).mp p;omega,
    fun p=>n p.1.1,?_,e,fun _ i j=>row _ (by omega) (by omega)⟩
  · intro z j h v;rw [col _ (by omega) (by omega),col _ (by omega) (by omega)];omega
  unfold Q;rw [duoSame (by omega) (by omega) (by omega) (by omega),
    duoSame (by omega) (by omega) (by omega) (by omega),y]

theorem voidZero (s : Size a c) (law : Hinge.GuardedLaw a c) : VoidLaw a c (a-4) 0 := by
  have := s.width;have := s.offset
  intro P f st d
  have z : ¬P (3*a-3) := st.not .z rfl
  have y : ¬P (3*a-2) := st.not .y rfl
  have x : ¬P (3*a-1) := st.not .x rfl
  have o : ¬P (3*a) := st.not .o rfl
  apply f.dry s (st.not .p rfl) (fun p=>False.elim (z p)) (fun p=>False.elim (o p))
    (f.none s law z (iff_of_false y x)) _ (fun p=>False.elim (x p)) (fun h p=>d h p.1)
  intro i j h p
  rcases (show i=3*a-3 ∨ i=3*a-2 ∨ i=3*a-1 ∨ i=3*a by omega) with rfl|rfl|rfl|rfl
  · exact z p.1
  · exact y p.1
  · exact x p.1
  exact o p.1

theorem dryZY (s : Size a c) (law : CoverLaw a c) (l : k a c+1≤i) (r : i≤a-6) :
    Law a c i 3 := by
  have := s.width;have := s.offset
  intro P f
  have x : ¬P (3*a-1) := f.stamp.not .x rfl
  have o : ¬P (3*a) := f.stamp.not .o rfl
  have e := f.canPair s law l .y 1 rfl rfl rfl rfl rfl rfl (by simp [atPoint];omega)
  have q := f.two (m:=2) s .z .y rfl rfl rfl rfl (by decide) rfl
    (by simp [atPoint]) (by simp [atPoint]) (plain s (pen s) r)
  apply f.dry s (f.stamp.not .p rfl) (fun _=>l) (fun p=>False.elim (o p))
    (fun _=>refute e.2) _ (fun p=>False.elim (x p)) (by omega)
  intro j h u p
  rcases (show j=3*a-3 ∨ j=3*a-2 ∨ j=3*a-1 ∨ j=3*a by omega) with rfl|rfl|rfl|rfl
  · exact refute q.1 p
  · exact refute q.2 p
  · exact x p.1
  exact o p.1
#print axioms voidZero
#print axioms dryZY

end
end NearPass.Index
