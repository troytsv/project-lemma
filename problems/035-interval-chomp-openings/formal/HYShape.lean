import HLate
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

structure YField (a c r d : Nat) (P : Board) : Prop where
  row : Row a c d P
  core : ∀ i, i<d → P i
  gone : ¬P (a-2)
  tie : P (a-3) ↔ P (a-1)
  lid : ∀ j, j<a → T a P j → j<a-2
  roof : ∀ z, 2*a≤z → P z → 2*a+r-2≤z ∧ z<3*a-2
  flush : ¬P (a-3) → ¬T a P (a-3) ∧ ∀ z, 2*a≤z → ¬P z

theorem middleCut (g : Frame a c r d) (f : Ready a c d P) :
    YField a c r d (cut a c P (a-2)) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have keep (z) (l : a-3≤z) (h : z<a) (n : z≠a-2) :
      cut a c P (a-2) z := (hkeep (by omega) h).mpr ⟨f.ends g l h,n⟩
  have u := keep (a-3) (by omega) (by omega) (by omega)
  refine ⟨next f.row _,?_,fun p=>p.2 (.inl rfl),
    iff_of_true u (keep _ (by omega) (by omega) (by omega)),?_,?_,fun h=>False.elim (h u)⟩
  · intro i h; exact (before (by omega)).mpr (f.2.1 _ (by omega) (.inl h))
  · intro j h p; have := p.2; unfold D at this; omega
  intro z h p; have := p.2; unfold D at this; omega

theorem YField.stay (s : YField a c r d P) (g : Frame a c r d) (h : a≤x) :
    YField a c r d (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  refine ⟨next s.row x,fun i v => (before (by omega)).mpr (s.core i v),fun p=>s.gone p.1,?_,
    fun j l p => s.lid j l p.1,fun z l p => s.roof z l p.1,?_⟩
  · rw [before (by omega),before (y:=a-1) (by omega)]; exact s.tie
  intro z
  have w := s.flush (mt (before (by omega)).mpr z)
  exact ⟨fun p=>w.1 p.1,fun i v p=>w.2 i v p.1⟩

theorem YField.arc (s : YField a c r d P) (g : Frame a c r d) :
    Arc a c d P := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  refine ⟨s.row,fun q => s.gone q.2.1,?_,?_,s.core,?_⟩
  · rw [endCount g s.row,bit0 s.gone,popfull (fun z _ h => s.core z h)]
    by_cases w : P (a-3)
    · rw [bit1 w,bit1 (s.tie.mp w)]; omega
    rw [bit0 w,bit0 (mt s.tie.mpr w)]; omega
  · intro u; exact u.1 (s.tie.mp (u.2.mpr s.gone))
  intro x p h; have := s.roof x h p; omega

theorem YField.bound (s : YField a c r d P) (x) (p : P x) : x<3*a := by
  by_cases h : 2*a≤x
  · have := s.roof x h p; omega
  omega

theorem YField.anchor (s : YField a c r d P) (g : Frame a c r d)
    (x) (h : 2*a≤x) (p : P x) (l : c-2≤i) (u : i≤c-1) :
    T a P i ∧ D a c (a+i) x := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have := s.roof x h p
  have w : D a c (a+i) x := by unfold D; omega
  exact ⟨s.row.2.2 x p _ (.inr (by omega)) w,w⟩

end
end EvenH
