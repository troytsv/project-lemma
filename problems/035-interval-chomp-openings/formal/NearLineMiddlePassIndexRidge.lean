import NearLineMiddlePassIndexLink
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem linked (p : P x) (q : P y) (l : ¬D a c x y) (r : ¬D a c y x)
    (h : Loss a c off (duo a c P x y)) : pair a c P x y := by
  have w : duo a c P x y=duo a c P y x := by
    funext z;apply propext;rw [duoEq,duoEq];exact and_congr_right (fun _=>and_comm)
  exact ⟨⟨⟨q,l⟩,h⟩,⟨p,r⟩,by rw [w] at h;exact h⟩

theorem peakZY (s : Size a c) (pr : Anchor.Pen.Law a c) (k : Peak a c) (law : CoverLaw a c) :
    Law a c (a-4) 19 := by
  have := s.width; have := s.offset;have := s.even
  have ke : NearPass.k a c=a+1-c := rfl
  apply peak19 s pr k
  intro P f
  let R := cut a c P (2*a+1)
  let Q := duo a c P (2*a+1) (4*a-5)
  have d := f.cover s (f.stamp.not .o rfl) (by omega)
  have y := f.highC1 s f.tip (f.stamp.not .o rfl)
  have e : ∀ z, z<3*a → (Q z ↔ R z) := fun _ _ => ⟨And.left, fun g=>survives g (by omega) (by omega)⟩
  have w : ∀ z, 2*a+1<z → z<3*a → (Q z ↔ P z) :=
    fun _ _ _ => duoSame (by omega) (by omega) (by omega) (by omega)
  apply linked (f.before s (by omega) (by omega)) (f.tip rfl) (by unfold D;omega) (by unfold D;omega)
  apply law.ridge (h:=c-6) (P:=Q)
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),
    fun _ j t=>(e _ (by omega)).mpr (d.row _ j t),
    fun _ j t=>(e _ (by omega)).trans (d.left _ j t),
    (e _ (by omega)).mpr d.start,fun _ p j=>d.high _ p.1 j⟩,by omega,by omega,by omega,
    ?_,?_,?_,?_,by omega,
    (w _ (by omega) (by omega)).mpr (f.stamp.has .y rfl),
    fun p=>f.stamp.not .x rfl p.1.1⟩
  · intro z j t;rw [w _ (by omega) (by omega),f.fullC _ (by omega) (by omega)];omega
  · intro z j;unfold Q duo;rw [cut,y _ j];unfold D;omega
  · intro z j t;omega
  intro _
  exact .inr ⟨iff_of_true ((w _ (by omega) (by omega)).mpr
    ((f.fullC _ (by omega) (by omega)).mpr (by omega)))
    ((w _ (by omega) (by omega)).mpr (f.stamp.has .z rfl)),
    fun p=>((f.fullC _ (by omega) (by omega)).mp p.1.1) (by omega)⟩

#print axioms peakZY

end
end NearPass.Index
