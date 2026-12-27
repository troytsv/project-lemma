import NearLineMiddleHingeOddShift
namespace NearPass.Hinge.OddFar
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500


theorem zeroAfter (s : Size a c) (tl : TwoRowsLaw a c) (h : Split a c r P)
    (p : P (a+i)) (l : c-2≤i) (d : i<a) (e : T a (cut a c P (a+i)) a%2=1) :
    goodAt a c off (cut a c P (a+i)) (2*a) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.odd;have :=h.top
  let Q:=duo a c P (a+i) (2*a)
  let R:=cut a c P (a+i)
  have v : R (2*a) := survives (h.cols 0 (by omega)) (by omega) (by omega)
  have b : Rows a c Q := by
    refine ⟨duoFrame h.toFrame (by omega) (by omega),?_,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (h.row 0 (by omega)),
      fun p =>p.2 (.inl rfl)⟩
    intro z p;have :=h.bound _ p.1.1;have :=p.2;unfold D at this;omega
  have eb : above a Q%2=0 := by
    have v : above a R+1=above a P :=dPop (by omega) (by omega) (by omega) p
    have g : above a Q=above a R := cPop (by omega) (by omega)
    have :=rowOdd s h;omega
  have ec : T a Q a%2=0 := by
    have y : T a Q a+1=T a R a := dPop (by omega) (by omega) (by omega) v
    change T a R a%2=1 at e;omega
  have m : F a c Q=F a c R := cPop (by omega) (by omega)
  refine ⟨v,show Loss a c off Q from ?_⟩
  by_cases j : 1<r
  · apply (tl b).mpr
    apply Two.oddMin (b:=1) eb ec _ rfl
    refine ⟨⟨by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      (h.cols 1 j)⟩,?_⟩
    intro z p;have :=p.2.2;unfold D at this;omega
  have fg : F a c Q%2=0 := by
    rw [m];unfold R
    by_cases z : i<k a c
    · rw [noFar s h p l z e]
    have f:=farCut s h (i:=i) (by omega) d
    rw [counts s] at e;omega
  have en : L a c Q%2=0 := by rw [counts s] at ec;omega
  by_cases z : i<k a c
  · have no : F a c Q=0 := m.trans (noFar s h p l z e)
    apply Pen.evenSep s tl b eb en fg
    intro y _ t q
    have := q.1
    exact (popVoid no (by omega) (by omega) q.2).elim
  have rr : r=1 := by have :=h.pos;omega
  subst r
  rcases h.style with f|f|f
  · apply Pen.evenSep s tl b eb en fg
    intro y _ t q;have :=q.1
    exact (f _ (by omega) (by omega) q.2.1.1).elim
  · exact (tl b).mpr (bothEven s eb en fg (spaced s h f (by omega) d fg))
  exact Pen.evenSep s tl b eb en fg
    (fun _ p _ q => spread s h f ⟨p.1,p.2.1.1⟩ ⟨q.1,q.2.1.1⟩)

#print axioms zeroAfter

end
end NearPass.Hinge.OddFar
