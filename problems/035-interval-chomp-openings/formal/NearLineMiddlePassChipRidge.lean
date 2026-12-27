import NearLineMiddlePassChipPair
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem Basis.ridge (s : Size a c) (law : CoverLaw a c) (f : Basis a c (a-4) 5 P) :
    Quiet a c P (2*a+1) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (2*a+1) (2*a+k a c+2)
  have h := f.cover s (f.st.not .o rfl) (by omega)
  have y : ∀ z, z<2*a+k a c+2 → (Q z ↔ cut a c P (2*a+1) z) :=
    fun _ _ => ⟨And.left, fun g=>survives g (by omega) (by omega)⟩
  have w : ∀ z, 2*a+k a c+2<z → z<3*a → (Q z ↔ P z) :=
    fun _ _ _ => duoSame (by omega) (by omega) (by omega) (by omega)
  apply refute (y:=2*a+k a c+2)
  refine ⟨survives ((f.fullC _ (by omega) (by omega)).mpr (by omega)) (by omega) (by omega),?_⟩
  apply law.special (P:=Q)
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),
    fun _ j t=>(y _ (by omega)).mpr (h.row _ j t),
    fun _ j t=>(y _ (by omega)).trans (h.left _ j t),
    (y _ (by omega)).mpr h.start,fun _ p j=>h.high _ p.1 j⟩,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      ((f.fullC _ (by omega) (by omega)).mpr (by omega)),
    fun p=>p.2 (.inl rfl),?_,fun p=>((f.fullC _ (by omega) (by omega)).mp p.1.1) (by omega),
    (w _ (by omega) (by omega)).mpr (f.st.has .z rfl),
    fun p=>f.st.not .y rfl p.1.1,
    (w _ (by omega) (by omega)).mpr (f.st.has .x rfl),?_⟩
  · intro z l u t
    rw [w _ (by omega) (by omega),w _ (by omega) (by omega),
      f.fullC _ (by omega) (by omega),f.fullC _ (by omega) (by omega)]
    omega
  intro z j
  constructor
  · intro p;have := h.high _ p.1 j;have := p.2;unfold D at this;omega
  rintro rfl
  exact ⟨⟨f.fullD _ (by omega) (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩

theorem bare5 (s : Size a c) (sw : Hinge.GuardedLaw a c) (cover : CoverLaw a c)
    (ch : Chips a c) (l : k a c<i) : VoidLaw a c i 5 := by
  have := s.width;have := s.offset
  intro P f st d
  have v : Basis a c i 5 P := ⟨f,st,d⟩
  have g := v.twice (m:=4) s .z .x rfl rfl rfl rfl (by decide) (double0 s sw)
  refine f.dry s (st.not .p rfl) (fun _=>l) (fun _=>st.has .x rfl) ?_
    (exactEnds s (refute g.1) (fun w=>st.not .y rfl w.1) (refute g.2) (fun w=>st.not .o rfl w.1))
    (fun _ t j h=>f.chip s st .z rfl rfl rfl v.off j h (ch.x i t))
    (fun e p=>d e p.1)
  intro _
  by_cases r : i=a-4
  · subst i;exact v.ridge s cover
  have w : Face a c i 5 P := ⟨f,by omega,st,by rw [f.flat s (st.not .p rfl)]⟩
  exact refute (w.canPair s cover l .x 1 rfl rfl rfl rfl rfl rfl (by simp [atPoint];omega)).2

#print axioms bare5

end
end NearPass.Index
