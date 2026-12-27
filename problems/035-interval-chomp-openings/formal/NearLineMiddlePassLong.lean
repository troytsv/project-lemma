import NearLineMiddlePassCoreShift
import NearLineMiddleProtectedSpineClose
namespace NearPass.Fold
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Anchor

theorem Core.extended (s : Size a c) (f : Core a c i P)
    (pr : Pen.Law a c) (g : i≤a-6)
    (r : ∀ z, P z → z<4*a) (n : ¬P (3*a-3)) (q : P (3*a-2) ↔ P (3*a-1))
    (d : pairs P (3*a) (3*a+(c-4))) (v : ¬P (3*a+(c-4))) :
    goodAt a c off (cut a c P (2*a+(c-3))) (2*a+2*(c-1)) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := f.long s
  let Q := duo a c P (2*a+(c-3)) (2*a+2*(c-1))
  have m : ∀ z, 2*a≤z → z<3*a-3 → (Q z ↔ z≠2*a+i ∧ z≠2*a+(c-3) ∧ z≠2*a+2*(c-1)) := by
    intro z j h;unfold Q;rw [duoBefore (by omega) (by omega),f.fullC _ j h]
  have j : P (2*a+2*(c-1)) := (f.fullC _ (by omega) (by omega)).mpr (by omega)
  refine ⟨survives j (by omega) (by omega),
    SpineBand.longLaw s (lowLaw s) (Table.highRule s) (packets s) pr (P:=Q) ?_⟩
  refine ⟨duoFrame f.toFrame (by omega) (by omega),
    fun _ _=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.fullB _ (by omega) (by omega)),
    fun _ _=>(m _ (by omega) (by omega)).mpr (by omega),fun p=>p.1.2 (.inl rfl),
    ?_,?_,?_,fun p=>n p.1.1,?_,
    d.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)),?_⟩
  · intro z l w e;rw [m _ (by omega) (by omega),m _ (by omega) (by omega)];omega
  · have cnt := cutCount (P:=Q) (l:=2*a+2*(c-1)+1) (r:=3*a-3) (x:=2*a+i) (by omega) (by omega)
      (by intro z l w;rw [m _ (by omega) (by omega)];omega)
    rw [Gap.add _ (j:=2*a+2*(c-1)+1) (by omega) (by omega),pop0 (r:=2*a+2*(c-1)+1)
      (by intro z l w p;have := (m _ (by omega) (by omega)).mp p;omega)];omega
  · intro _;rw [m _ (by omega) (by omega),m _ (by omega) (by omega)];omega
  · unfold Q
    rw [duoSame (by omega) (by omega) (by omega) (by omega),duoSame (by omega) (by omega) (by omega) (by omega)]
    exact q
  intro z p
  have := r z p.1.1;have := p.1.2;have := p.2;unfold D at *
  have : z≠3*a+(c-4) := fun t=>v (t ▸ p.1.1);omega

#print axioms Core.extended

end
end NearPass.Fold
