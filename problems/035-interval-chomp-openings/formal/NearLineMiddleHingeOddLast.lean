import NearLineMiddleHingeOddCounts
namespace NearPass.Hinge.OddFar
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500


theorem edgePoint (s : Size a c) (h : Split a c r P) (p : P (3*a-1)) :
    P (a+(c-2)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.odd;have :=h.top
  have d :=h.center
  apply Classical.byContradiction;intro n
  rw [Gap.add _ (j:=a+(c-2)+1) (by omega) (by omega),
    pop0 (r:=a+(c-2)+1) (by intro z l r;rw [show z=a+(c-2) by omega];exact n),
    popfull (by
      intro z b d;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
      exact Hall.forced s h.toFrame p (by omega) (by omega) (by omega) (by omega))] at d
  omega

theorem evenAfter (s : Size a c) (h : Split a c r P) (p : P (3*a-1)) :
    ∃ b, MinB a (cut a c (duo a c P (2*a-1) (a+1)) a) b ∧ b%2=0 := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.odd;have :=h.top
  have e := edgePoint s h p
  obtain ⟨x,l,d,v,g⟩ := popMin (show pop P (a+2) (a+(c-2)+1)≠0 from
    fun n => popVoid n (by omega) (by omega) e)
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le (show a≤x by omega)
  refine ⟨b,⟨survives ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr v)
    (by omega) (by omega),?_⟩,?_⟩
  · intro i n q
    have :=q.2;have :=q.1.2;unfold D at *
    exact g _ (by omega) (by omega) q.1.1.1
  by_cases o : b%2=0
  · exact o
  by_cases m : 2≤r
  · exact (g _ (by omega) (by omega) (h.row 2 m)).elim
  have q:= h.bp (a+(b-1)) (by omega) (by omega) (by omega)
  rw [show a+(b-1)+1=a+b by omega] at q
  exact (g _ (by omega) (by omega) (q.mpr v)).elim

theorem toOrigin (s : Size a c) (ol : OriginLaw a c) (h : Split a c r P)
    (e : F a c (cut a c P (2*a-1))%2=1) : goodAt a c off (cut a c P (2*a-1)) (a+1) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.odd;have :=h.top
  have p : P (3*a-1) := by
    apply Classical.byContradiction;intro n
    have w : F a c (cut a c P (2*a-1))=F a c P := by
      apply popEq;intro i b v;unfold cut;apply and_iff_left_of_imp
      intro q;unfold D;have m : i≠3*a-1 := fun t => n (t ▸ q);omega
    rw [w,farEven s h] at e;omega
  have last:=h.high (2*a-1) (by omega) (by omega)
  have one : P (a+1) := h.row _ (by omega)
  let Q:=duo a c P (2*a-1) (a+1)
  have eb : above a Q+2=above a P :=
    duoCount last one (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := rowOdd s h
  obtain ⟨b,n,w⟩:=evenAfter s h p
  have q : F a c Q=F a c (cut a c P (2*a-1)) := by
    apply popEq;intro z l d
    unfold Q duo cut;apply and_iff_left_of_imp;intro i
    have j : z≠2*a+k a c := fun t =>farZero s h (t ▸ i.1)
    unfold D;omega
  refine ⟨survives one (by omega) (by omega),ol.odd (P:=Q)
    ⟨duoFrame h.toFrame (by omega) (by omega),
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (h.row 0 (by omega)),
      fun z => z.1.2 (.inl rfl),
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (h.cols 0 (by omega)),
      ?_,?_⟩ (by omega) (by rw [q];exact e) n w⟩
  · intro z p;have :=h.bound _ p.1.1;have :=p.1.2;unfold D at this;omega
  intro z p l;have := p.2;unfold D at this;omega

#print axioms toOrigin

end
end NearPass.Hinge.OddFar
