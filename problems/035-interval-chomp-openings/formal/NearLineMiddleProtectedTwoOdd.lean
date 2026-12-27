import NearLineMiddleProtectedTwoTruncate
namespace NearPass.Two
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z v w d h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem equality (s : Size a c) (f : Rows a c P) (o : above a P%2=1)
    (p : First a c P b) (g : L a c P%2=1) (q : Right a c P b)
    (h : ∀ z, Right a c P z → b≤z) (m : ¬Reach a c P) : L a c P=1 := by
  apply Classical.byContradiction
  intro d
  by_cases r : F a c P=1
  · obtain ⟨z,w,n⟩ := leftMax (show L a c P≠0 by omega)
    have j : b<z := by
      have := n b p.mem
      by_cases e : z=b
      · exact False.elim (d (p.mem.only (by intro y v;have := n y v;have := p.least y v;omega)))
      omega
    have := beforeLast w n
    have k : V a c P z=0 := by
      apply Classical.byContradiction;intro v;obtain ⟨x,y,t⟩:=vPoint s v
      have := q.uniq s r y;omega
    exact m (clearShot s o (by omega) (Nat.le_of_lt w.1) (w.force s f (by omega)) (by omega) (by omega))
  exact m (shrink s f o p g q h r (.inl ⟨by omega,fun _=>d⟩))

theorem odd (s : Size a c) (f : Rows a c P) (o : above a P%2=1)
    (u : F a c P≠0) (m : ¬Reach a c P) : Valid a c P := by
  have := s.width;have := s.offset
  obtain ⟨i,q,h⟩ := rightMin s u
  have g : L a c P%2=1 := by
    by_cases e : L a c P%2=1
    · exact e
    have v : V a c P (k a c)=0 := pop0 (by intro z l r;unfold k at *;omega)
    exact False.elim (m (clearShot s o (t:=k a c) (by unfold k;omega) (by omega)
      (q.force s f (by have := q.1;unfold k;omega) (by omega)) (show L a c P%2=0 by omega) (by omega)))
  obtain ⟨b,p⟩ := leftMin (show L a c P≠0 by omega)
  obtain ⟨r,w⟩:=align s f o p g q h m
  have v : i=b → L a c P=1 := by intro e;subst i;exact equality s f o p g q h m
  have e : b%2=0 := by
    by_cases z : b%2=0
    · exact z
    by_cases l : i=b
    · by_cases d : F a c P=1
      · exact False.elim (m (singletons s f p q r (by omega) (v l) d))
      exact False.elim (m (shrink s f o p g q h d (.inr (by omega))))
    have := p.mem.1
    have one : T a P (b+1)=1 := popSingle (by omega) (by omega) p.mem.2 (by
      intro z l r y;obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le l;have := p.least t ⟨by omega,y⟩;omega)
    exact False.elim (m (restore s f p (by omega) (t:=b+1) (by omega) (by omega)
      (by rw [one]) (by rw [vAll s (by intro j q;have := h j q;omega)];exact w)))
  refine .inr ⟨o,g,w,?_,b,p,e,fun j y=>by have := h _ y;omega⟩
  intro t d v x y
  by_cases k : P (a+t)
  · exact m (clearShot s o d v k x y)
  rw [tAll v (missing s f k v).1] at x;omega

#print axioms odd
#print axioms equality
end
end NearPass.Two
