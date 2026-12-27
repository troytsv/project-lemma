import NearLineMiddleCanopyOneLeaf
namespace NearPass.Index.Single
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


open Hinge
theorem Head.even (s : Size a c) (sw : GuardedLaw a c) (h : Head a c P)
    (l : 3≤t) (r : t<c-2) (o : t%2=1)
    (n : F a c (cut a c P (a+t))%2=0)
    (endpt : ¬P (3*a-1) ∨ ¬P (3*a-2)) :
    goodAt a c off (cut a c P (a+t)) (a+(t-1)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  let Q:=duo a c P (a+t) (a+(t-1))
  have roof (z) (p : Q z) := h.roof s r p.1
  have row (z) (b : a≤z) (d : z<2*a) : Q z ↔ z≠a+t ∧ z≠a+(t-1) := by
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (h.row _ b d)]
  have near (z) (b : 2*a≤z) (d : z<2*a+k a c) :
      Q z ↔ z≠2*a+1 ∧ z<2*a+(t-1) := by
    unfold Q;rw [duoEq];unfold D
    by_cases e : z<2*a+(c-2)
    · rw [h.left _ b e];omega
    omega
  have center : pop Q (a+(c-2)) (a+2*(c-1))%2=0 := by
    rw [popfull (by intro z b d;rw [row _ (by omega) (by omega)];omega)]
    omega
  have last : ¬Q (3*a-2) ∨ ¬Q (3*a-1) := by
    rcases endpt with e|e
    · exact .inr (fun p => e p.1.1)
    exact .inl (fun p =>e p.1.1)
  have far : F a c Q%2=0 := by
    unfold Q;rw [h.tail s r (by omega) (by omega)];exact n
  have edge : Q (3*a-2) → 1=1 ∧ ¬Q (3*a-1) ∧ Q (a+(c-3)) := by
    intro p
    obtain ⟨ne,w⟩:=show ¬Q (3*a-1) ∧ t<c-3 from by
      have ne :=last.resolve_left (fun k =>k p)
      refine ⟨ne,?_⟩
      by_cases w : t<c-3
      · exact w
      have z : F a c Q=1 := by
        apply popSingle (by omega) (by omega) p
        intro y l d q
        have g:=q.1.2;unfold D at g
        have :=show y≠3*a-1 from fun m=>ne (m ▸ q)
        omega
      omega
    exact ⟨rfl,ne,(row _ (by omega) (by omega)).mpr (by omega)⟩
  refine ⟨survives (h.row _ (by omega) (by omega)) (by omega) (by omega),
    sw (P:=Q) (r:=1)
      ⟨duoFrame h.toFrame (by omega) (by omega),by omega,by omega,by omega,
      ?_,?_,?_,center,?_,?_,?_,?_,fun i p => by have :=roof _ p;omega,
      .inr (.inr ⟨⟨t,r,by rw [row _ (by omega) (by omega)];omega⟩,far,edge,?_⟩)⟩
      (Neutral.empty s center roof)⟩
  · intro i d;rw [row _ (by omega) (by omega)];omega
  · intro z b d e;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  · intro z b d;rw [row _ (by omega) (by omega)];omega
  · intro i d;rw [near _ (by omega) (by omega)];omega
  · rw [near _ (by omega) (by omega)];omega
  · intro z b d e;rw [near _ (by omega) (by omega),near _ (by omega) (by omega)];omega
  · intro z b d e;omega
  intro z b d;rw [near _ (by omega) (by omega)];omega

theorem Head.lowB (s : Size a c) (sw : GuardedLaw a c) (h : Head a c P)
    (l : 3≤i) (r : i<c-2) (o : i%2=1)
    (branch : F a c (cut a c P (a+i))%2=1 → ¬P (3*a-1))
    (endpt : ¬P (3*a-1) ∨ ¬P (3*a-2)) : ¬goodAt a c off P (a+i) := by
  intro w; apply (recursion.mp w.2).2
  by_cases n : F a c (cut a c P (a+i))%2=1
  · exact ⟨_,h.odd s l r n (branch n)⟩
  exact ⟨_,h.even s sw l r o (by omega) endpt⟩

#print axioms Head.lowB

end
end NearPass.Index.Single
