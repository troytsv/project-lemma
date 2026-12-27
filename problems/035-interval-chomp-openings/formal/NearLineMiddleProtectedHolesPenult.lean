import NearLineMiddleProtectedHolesTwin
namespace NearPass.Band.Holes
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z d w v h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem endReply (s : Size a c) (tw : TwoRowsLaw a c) (u : Shape a c d P)
    (v : x=2*a-2 ∨ x=2*a-1 ∧ ¬P (3*a-1)) :
    ¬Loss a c off (cut a c P x) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd;have := u.mode
  have eq : k a c=a+1-c := rfl
  let Q := duo a c P x (2*a)
  have same : ∀ z, 2*a<z → z<3*a → (Q z ↔ P z ∧ z<x+a) := by
    intro z l h;unfold Q;rw [duoEq];apply and_congr_right;intro _;unfold D;omega
  have keep : ∀ z, 2*a<z → z<3*a-2 → (Q z ↔ P z) := by
    intro z l h;rw [same _ l (by omega)];exact and_iff_left (by omega)
  have b := u.high x (by omega) (by omega)
  have f : Rows a c Q :=
    ⟨duoFrame u.toFrame (by omega) (by omega),fun _ r=>u.bound _ r.1.1,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.b0,fun r=>r.2 (.inl rfl)⟩
  apply done (survives u.c0 (by omega) (by omega))
  apply (tw f).mpr
  refine AfterEnd.valid s (d:=d) ⟨f,u.mode,
    u.first.byEq (by omega) (fun _ _ _=>keep _ (by omega) (by omega)),fun r=>u.c1 r.1.1,?_,
    (keep _ (by omega) (by omega)).trans
      (u.head.trans (keep _ (by omega) (by omega)).symm),
    fun e r=>u.skip e r.1.1,?_,?_⟩
  · rw [popEq (Q:=P) (fun _ _ _=>keep _ (by omega) (by omega))];exact u.mid
  · rcases v with v|⟨v,w⟩
    · exact u.tail.restrict (i:=x+a) (by omega) (fun _ _ _=>same _ (by omega) (by omega)) (by omega)
    apply u.tail.byEq (by omega)
    intro z l h;rw [same _ (by omega) h]; apply and_iff_left_of_imp
    intro p;by_cases e : z=3*a-1
    · exact False.elim (w (e ▸ p))
    omega
  unfold above Q duo
  rw [cPop (by omega) (by omega)]
  have := dPop (a:=a) (c:=c) (l:=a) (r:=2*a) (by omega) (by omega) (by omega) b
  have n := u.oddB s;unfold above at n;omega

#print axioms endReply
end
end NearPass.Band.Holes
