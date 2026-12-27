import NearLineMiddleFringeWide
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


open Hinge

theorem Ledge.oddB (s : Size a c) (sw : GuardedLaw a c) (u : Ledge a c l P)
    (d : c-1≤i) (v : i<2*(c-1)) (o : i%2=1) (h : i=c-1 → ¬P (3*a+1)) :
    pair a c P (a+i) (a+(i-1)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  let Q:=duo a c P (a+i) (a+(i-1))
  have p:=u.row (a+i) (by omega) (by omega)
  have q:=u.row (a+(i-1)) (by omega) (by omega)
  have row (z) (b : a≤z) (t : z<2*a) : Q z ↔ z≠a+i ∧ z≠a+(i-1) := by
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (u.row _ b t)]
  have col (z) (t : 2*a≤z) (r : z<3*a) : Q z ↔ z<2*a+(i-1) ∧ z≠2*a+l :=by
    unfold Q;rw [duoEq];unfold D
    by_cases e:z<2*a+k a c
    · rw [u.left _ t e];omega
    omega
  have center : pairs Q (a+(c-2)) (a+2*(c-1)) := by
    intro z b r e;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  apply both p q (by omega) (by omega) (by omega)
  refine sw (P:=Q) (r:=l) ⟨duoFrame u.toFrame (by omega) (by omega),
      by omega,u.odd,by omega,fun _ _=>(row _ (by omega) (by omega)).mpr (by omega),
      ?_,fun _ _ _=>(row _ (by omega) (by omega)).mpr (by omega),center.even (by omega),
      fun _ _=>(col _ (by omega) (by omega)).mpr (by omega),?_,?_,?_,
      fun _ w=>u.limit _ w.1.1,.inl ?_⟩ (Neutral.paired s center)
  · intro z b r e;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  · rw [col _ (by omega) (by omega)];omega
  · intro z b r e;rw [col _ (by omega) (by omega),col _ (by omega) (by omega)];omega
  · intro z b r e;unfold Q;rw [duoEq,duoEq]
    unfold D
    by_cases f:z=3*a
    · subst z
      by_cases g:i=c-1
      · exact iff_of_false (fun p=>u.empty p.1) (fun p=>h g p.1)
      exact iff_of_false (fun p=>u.empty p.1) (fun p=>by have :=p.2;omega)
    rw [u.strip z (by omega) r (by omega)]
    exact and_congr_right (fun _=>by omega)
  intro z b r;rw [col _ (by omega) r];omega

theorem Ledge.high (s : Size a c) (sw : GuardedLaw a c) (u : Ledge a c l P)
    (b : c-2≤i) (v : i≤a-3) (h : i=c-1 → ¬P (3*a+1)) : won a c (cut a c P (a+i)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  by_cases m:2*(c-1)≤i
  · have g:=(u.wide s (i:=c-2) (by omega) (by omega) (by omega) m v (by omega)).2
    exact done g.1 g.2
  by_cases t:i%2=0
  · have g:=(u.wide s b (by omega) t (j:=k a c) (by omega) (by omega) (by omega)).1
    exact done g.1 g.2
  have g:=(u.oddB s sw (by omega) (by omega) (by omega) h).1
  exact done g.1 g.2

#print axioms Ledge.high

end
end NearPass.Index
