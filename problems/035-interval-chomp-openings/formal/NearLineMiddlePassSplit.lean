import NearLineMiddlePassFill
import NearLineMiddleFringeSpec
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

theorem hingeEnd (s : Size a c) (f : Core a c (a-4) P)
    (law : Hinge.GuardedLaw a c) (n : ¬P (3*a-3))
    (y : P (3*a-2) ↔ P (3*a-1)) (l : 1≤r) (u : r<c-2) (p : r%2=1)
    (o : ¬P (3*a+(r-1))) (aligned : pairs P (3*a) (3*a+(r-1))) : Quiet a c P (2*a+r) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (2*a+r) (2*a+k a c)
  have row : ∀ z, a≤z → z<2*a → Q z := by
    intro z j h;exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.fullB _ j h)
  have col : ∀ z, 2*a≤z → z<3*a-3 → (Q z ↔ z≠2*a+r ∧ z≠2*a+k a c ∧ z≠3*a-4) := by
    intro z j h;unfold Q;rw [duoBefore (by omega) (by omega),f.fullC _ j h];omega
  have matchD : ∀ z, 3*a≤z → z<3*a+(r-1) → (Q z ↔ P z) := by
    intro z l u;unfold Q;rw [duoEq,and_iff_left (by unfold D;omega)]
  have roof : ∀ z, Q z → z<3*a+(r-1) := by
    intro z p
    have : z≠3*a+(r-1) := fun h=>o (h ▸ p.1.1)
    have := p.1.2;have := p.2;unfold D at *;omega
  have e : pairs Q (a+(c-2)) (a+2*(c-1)) :=
    fun _ j h _=>iff_of_true (row _ (by omega) (by omega)) (row _ (by omega) (by omega))
  apply refute (y:=2*a+k a c)
  refine ⟨survives ((f.fullC _ (by omega) (by omega)).mpr (by omega)) (by omega) (by omega),?_⟩
  apply law (P:=Q) (r:=r) _ (Hinge.Neutral.paired s e)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),l,p,u,
    fun _ j=>row _ (by omega) (by omega),
    fun _ j h _=>iff_of_true (row _ (by omega) (by omega)) (row _ (by omega) (by omega)),
    fun _ j h=>row _ (by omega) h,e.even (by omega),fun _ l=>(col _ (by omega) (by omega)).mpr (by omega),
    fun p=>p.1.2 (.inl rfl),?_,fun z j h v=> (matchD _ j h).trans
      ((aligned _ j h v).trans (matchD _ (by omega) (by omega)).symm),roof,.inr (.inl ?_)⟩
  · intro z j h v;rw [col _ (by omega) (by omega),col _ (by omega) (by omega)];omega
  refine ⟨fun p=>p.2 (.inl rfl),?_,fun p=>by have := (col _ (by omega) (by omega)).mp p;omega,
    fun p=>n p.1.1,?_,e,fun _ i j=>row _ (by omega) (by omega)⟩
  · intro z j h v;rw [col _ (by omega) (by omega),col _ (by omega) (by omega)];omega
  unfold Q;rw [duoSame (by omega) (by omega) (by omega) (by omega),
    duoSame (by omega) (by omega) (by omega) (by omega),y]



end
end NearPass.Index
