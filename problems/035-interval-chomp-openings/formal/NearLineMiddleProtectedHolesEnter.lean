import NearLineMiddleProtectedHolesPlay
namespace NearPass.Band.Holes
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z d w v h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem enter (s : Size a c) (f : After a c false P)
    (v : (i=k a c-1) ∧ d=1 ∨ i=k a c+1 ∧ d=0) :
    Shape a c d (duo a c P (2*a+1) (2*a+i)) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have eq : k a c=a+1-c := rfl
  have top : ∀ z, z<3*a → first a c z → P z := by
    intro z r p; rw [f.base z (by omega)]
    exact ⟨p,by unfold D move;simp;omega⟩
  have g : Frame a c P := ⟨f.stays,fun z l p=>top z (by omega) p⟩
  let Q := duo a c P (2*a+1) (2*a+i)
  have bd : ∀ z, Q z → z<3*a := by
    intro z p;have h := f.clip z p.1.1;have l := p.1.2;have r := p.2
    change ¬D a c (3*a) z at h
    unfold D at h l r; omega
  have row : ∀ z, a≤z → z<3*a → (Q z ↔ z≠2*a+1 ∧ z≠2*a+i) := by
    intro z l h;unfold Q;rw [duoBefore (by omega) (by omega)];exact and_iff_right (top _ h (.inr (by omega)))
  have low : ∀ z, a≤z → z<2*a → Q z := fun _ l h=>(row _ l (by omega)).mpr (by omega)
  have far : ∀ z, 2*a+k a c+2≤z → z<3*a → Q z :=
    fun _ l h=>(row _ (by omega) h).mpr (by omega)
  refine ⟨duoFrame g (by omega) (by omega),by omega,bd,
    low _ (by omega) (by omega),low _ (by omega) (by omega),
    fun _ _ _ _=>iff_of_true (low _ (by omega) (by omega)) (low _ (by omega) (by omega)),
    fun _ _ _=>low _ (by omega) (by omega),
    (row _ (by omega) (by omega)).mpr (by omega),fun p=>p.1.2 (.inl rfl),
    ?_,?_,iff_of_true ((row _ (by omega) (by omega)).mpr (by omega))
      (far _ (by omega) (by omega)),?_,fun _ _=>low _ (by omega) (by omega),?_⟩
  · intro z l h o
    exact iff_of_true ((row _ (by omega) (by omega)).mpr (by omega))
      ((row _ (by omega) (by omega)).mpr (by omega))
  · change pop Q _ _%2=0
    by_cases z : d=0
    · rw [popfull (fun y l h=>(row _ (by omega) (by omega)).mpr (by omega))];omega
    have w := cutCount (x:=2*a+i) (l:=2*a+2*(c-1)) (r:=2*a+k a c+d) (P:=Q)
      (by omega) (by omega) (by
        intro y l h;rw [row _ (by omega) (by omega)];omega)
    omega
  · intro e q;exact q.2 (.inl (by omega))
  intro z l h o;exact iff_of_true (far _ (by omega) h) (far _ (by omega) (by omega))

#print axioms enter
end
end NearPass.Band.Holes

namespace NearPass.Band
open Interval NearRim

theorem holes {a c : Nat} (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) :
    ∀ P, After a c false P → ∀ i, i=k a c-1 ∨ i=k a c+1 →
    Loss a c off (duo a c P (2*a+1) (2*a+i)) := by
  intro P f i j
  by_cases w : i=k a c+1
  · exact Holes.play s ll hl (Holes.enter s f (d:=0) (.inr ⟨w,rfl⟩))
  exact Holes.play s ll hl (Holes.enter s f (d:=1) (.inl ⟨by omega,rfl⟩))

#print axioms holes
end NearPass.Band
