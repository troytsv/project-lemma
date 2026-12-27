import ShortStar
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
theorem Bright.plus (σ : Pass a c) (s : Bright a c r m w P) (o : only a r w P)
    (v : ∀ i, top a P i → i<w ∨ i=j) (l : w=m-1) (k : num a P%2=1)
    (g : right a r P 2%2=1) (b : T a P (a-1)) (p : top a P 0)
    (t : top a P j) (e : w≤j) : Loss a c σ.J P := by
  have := s.size; have := s.pivot; have := s.length
  apply s.turn σ (.inl ⟨p,s.leftB 2 (by omega)⟩) (s.leftB 1 (by omega))
  · intro x h d
    rw [o x h d,l]
    exact s.edge σ p b
  have recov (i) (d : top a P i) (ne : i≠j) :
      Loss a c σ.J (duo a c P (2*a+i) (2*a+j)) := by
    have y := touches s.toCeiling i j t ne
    have := numCut s.toCeiling d
    have := numCut (s.stay _) y
    apply ((s.trim i).trim j).window σ ((o.stay s.wide c i).stay s.wide c j) _ (by omega)
      (by omega)
    · rw [right,popEq (Q:=T a (cut a c P (2*a+i))) (fun z _ u =>
        (keepAB a c j (cut a c P (2*a+i))).2 z u),
        popEq (Q:=T a P) (fun z _ u => (keepAB a c i P).2 z u)]
      exact g
    intro z h
    exact (v z h.1.1).resolve_right (fun k => h.2 (.inl (by rw [k])))
  intro i d
  by_cases ne : i=j
  · subst i
    apply reply (touches s.toCeiling j 0 p (by omega))
    rw [swap]; exact recov 0 p (by omega)
  exact reply (touches s.toCeiling i j t ne) (recov i d ne)
#print axioms Bright.plus
end
end Layers
