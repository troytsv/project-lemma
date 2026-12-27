import NearLineMiddleCanopyOneSparse
namespace NearPass.Index.Single
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem Sparse.loss (s : Size a c) (h : Sparse a c t P) : Loss a c off P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=h.low;have :=h.hi
  refine recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,d⟩
  by_cases j : x<a
  · exact h.free s _ j ⟨p,d⟩
  by_cases k' : x=a
  · subst x
    obtain ⟨i,l,b,q⟩:=popPoint (show pop P (2*a+k a c) (3*a) ≠0 by
      change F a c P≠0;have :=h.par;omega)
    exact (recursion.mp d).2 ⟨_,(h.first s q l).1⟩
  by_cases u : x<a+(c-2)
  · exact (recursion.mp d).2 ⟨_,h.lowMove s p (by omega) u⟩
  by_cases m : x<2*a
  · exact h.rest s p (by omega) m d
  by_cases q : x=2*a
  · subst x;exact h.c0 s d
  exact (recursion.mp d).2 ⟨_,(h.first s p (h.gap _ p (by omega))).2⟩

structure Head (a c : Nat) (P : Board) : Prop extends Frame a c P where
  row : ∀ z, a≤z → z<2*a → P z
  left : ∀ z, 2*a≤z → z<2*a+(c-2) → (P z ↔ z≠2*a+1)
  high : ∀ z, P z → 3*a≤z → 3*a+k a c+1≤z ∧ z<4*a-3

theorem Head.roof (s : Size a c) (h : Head a c P) (r : t<c-2)
    (p : cut a c P (a+t) z) : z<3*a := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  by_cases b : z<3*a
  · exact b
  have :=h.high _ p.1 (by omega);have :=p.2;unfold D at this;omega

theorem Head.tail (s : Size a c) (h : Head a c P) (r : t<c-2) (l : 0<t)
    (d : i≤t) : F a c (duo a c P (a+t) (a+i))=F a c (cut a c P (a+t)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have := h.row (a+t) (by omega) (by omega)
  apply popEq;intro z b v
  unfold duo cut;apply and_iff_left_of_imp;intro p
  have :=p.2;unfold D at *;omega

theorem Head.odd (s : Size a c) (h : Head a c P) (l : 3≤t) (r : t<c-2)
    (n : F a c (cut a c P (a+t))%2=1) (last : ¬P (3*a-1)) :
    goodAt a c off (cut a c P (a+t)) (a+1) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  let Q:=duo a c P (a+t) (a+1)
  refine ⟨survives (h.row _ (by omega) (by omega)) (by omega) (by omega),
    Sparse.loss s (t:=t) (P:=Q)
      ⟨duoFrame h.toFrame (by omega) (by omega),l,r,?_,?_,?_,?_,?_⟩⟩
  · intro z b d
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (h.row _ b d),and_comm]
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      ((h.left _ (by omega) (by omega)).mpr (by omega))
  · intro z p d;have :=p.2;unfold D at this;omega
  · intro z p;have :=h.roof s r p.1
    have ne : z≠3*a-1 :=fun e =>last (e ▸ p.1.1);omega
  unfold Q;rw [h.tail s r (by omega) (by omega)];exact n

#print axioms Head.odd

end
end NearPass.Index.Single
