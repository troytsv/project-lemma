import NearLineMiddleHingeOddCounts
namespace NearPass.Hinge.OddFar
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500


theorem toPlain (s : Size a c) (pl : PlainLaw a c) (h : Split a c r P)
    (l : k a c<i) (d : i<a-2) (p : P (a+i)) :
    goodAt a c off (cut a c P (a+i)) (a+k a c) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.odd;have :=h.top
  have q := h.high (a+k a c) (by omega) (by omega)
  let Q:=duo a c P (a+i) (a+k a c)
  have same (z) (b : z<2*a+k a c) (g : z≠a+i) (n : z≠a+k a c) : Q z ↔ P z :=
    duoSame (by omega) (by omega) g n
  have ab : above a Q+2=above a P :=
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  refine ⟨survives q (by omega) (by omega),pl (r:=r) (P:=Q)
    ⟨duoFrame h.toFrame (by omega) (by omega),h.pos,h.odd,h.top,?_,
      h.bp.byEq (by omega) (fun z b d =>same _ (by omega) (by omega) (by omega)),
      (same _ (by omega) (by omega) (by omega)).mpr (h.high _ (by omega) (by omega)),
      (same _ (by omega) (by omega) (by omega)).mpr (h.high _ (by omega) (by omega)),
      by have :=rowOdd s h;omega,?_,fun z=>h.gap z.1.1,
      h.cp.byEq (by omega) (fun _ _ _ =>same _ (by omega) (by omega) (by omega)),?_⟩⟩
  · intro j b;exact (same _ (by omega) (by omega) (by omega)).mpr (h.row _ b)
  · intro j b;exact (same _ (by omega) (by omega) (by omega)).mpr (h.cols _ b)
  intro z b;have :=h.bound _ b.1.1;have :=b.2;unfold D at this;omega

theorem noFar (s : Size a c) (h : Split a c r P) (p : P (a+i))
    (l : c-2≤i) (d : i<k a c) (e : T a (cut a c P (a+i)) a%2=1) :
    F a c (cut a c P (a+i))=0 := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.odd;have :=h.top
  by_cases m : c-2<i
  · apply pop0;intro z b r p;have :=p.2;unfold D at this;omega
  have g:=(clip s (by omega) (by omega) p).counts' s
  have n:=nearOdd s h (i:=i) (by omega) (by omega) (by omega)
  rw [counts s] at e
  have bound : F a c (cut a c P (a+i))≤1 := by
    unfold F
    rw [Gap.add _ (j:=3*a-1) (by omega) (by omega),pop0 (r:=3*a-1)
      (by intro z b r p;have :=p.2;unfold D at this;omega)]
    by_cases t : cut a c P (a+i) (3*a-1)
    · rw [popfull (by intro z b r;rw [show z=3*a-1 by omega];exact t)];omega
    rw [pop0 (by intro z b r;rw [show z=3*a-1 by omega];exact t)];omega
  omega

#print axioms toPlain

end
end NearPass.Hinge.OddFar
