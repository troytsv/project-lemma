import NearLineMiddleRidgeOneShort
import NearLineMiddleLowCTwin
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

structure Tri (a c h : Nat) (P : Board) extends Frame a c P where
  lo : 4≤h
  hi : h≤c-2
  low : ∀ z,a≤z → z<a+4 → P z
  last : P (2*a-1)
  top : ∀ z,a+k a c+h≤z → z<2*a-1 → ¬P z
  hold : ∃ z,a+k a c+3≤z ∧ z<2*a-1 ∧ P z
  n : above a P%2=0
  u : U a P h%2=0
  tail : ∀ z,2*a≤z → (P z ↔ z=2*a ∨ z=2*a+3)

theorem Tri.free (s : Size a c) (u : Tri a c h P) : AFree a c P := by
  have := s.width;have := s.offset;have ke : k a c=a+1-c := rfl
  refine LowC.aQuiet s (lowLaw s) (Table.highRule s) u.toFrame
    (u.low _ (by omega) (by omega)) ?_
  intro x b t g
  right
  obtain ⟨z,l,r,p⟩:=u.hold
  have f : 3<x := by
    by_cases h : 3<x
    · exact h
    have := LowC.oneAt (l:=a+k a c+x) p (by omega) (by omega) (by omega) (by omega) t g
    omega
  have e : T a P x=2 := by
    unfold T
    rw [Gap.add _ (j:=2*a+3) (by omega) (by omega),
      popSingle (l:=2*a) (r:=2*a+3) (by omega) (by omega) ((u.tail (2*a) (by omega)).mpr (by omega))
        (by intro z b d p;have := (u.tail _ b).mp p;omega),
      popSingle (l:=2*a+3) (by omega) (by omega) ((u.tail (2*a+3) (by omega)).mpr (by omega))
        (by intro z b d p;have := (u.tail _ (by omega)).mp p;omega)]
  omega

theorem Tri.tailReply (s : Size a c) (u : Tri a c h P) : ¬Loss a c off (cut a c P (2*a-1)) := by
  have := s.width;have := s.offset
  let Q:=cut a c P (2*a-1)
  have n : above a Q+1=above a P:=dPop (by omega) (by omega) (by omega) u.last
  have := u.n
  have b : Q a := survives (u.low _ (by omega) (by omega)) (by omega) (by omega)
  by_cases h : Loss a c off (cut a c Q a)
  · exact done b h
  have p : Q (2*a+3) := survives ((u.tail _ (by omega)).mpr (by omega)) (by omega) (by omega)
  refine done p (LowC.solo s (lowLaw s) (Table.highRule s) (common s).hall
    (duoFrame u.toFrame (by omega) (by omega)) ?_
    (survives b (by omega) (by omega))
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((u.tail _ (by omega)).mpr (by omega)))
    ?_ (fun t=>t.1.2 (.inl rfl)) ?_)
  · intro z t;by_cases j : z<2*a
    · omega
    have := (u.tail _ (by omega)).mp t.1.1;have := t.2;unfold D at *;omega
  · change above a (cut a c Q (2*a+3))%2=1
    rw [show above a (cut a c Q (2*a+3))=above a Q from cPop (by omega) (by omega)];omega
  change ¬Loss a c off (duo a c Q (2*a+3) a)
  rw [Rim.coverCut (by unfold D;omega)];exact h

#print axioms Tri.tailReply
end
end NearPass.Index
