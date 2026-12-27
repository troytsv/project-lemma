import DuoPassStopY
namespace Screen.DuoPass.Stop
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

theorem loss (s : Bounds a c k m) (f : Room a c (3*a) P)
    (q : ∀ j,j≤a → (P (3*a+j) ↔ j≠2))
    (x : P (4*a+1)) (t : ∀ z, P z → z≤4*a+1 ∨ 4*a+k+3≤z ∧ z≤5*a)
    (b : P (5*a)) (e : pop P (4*a+k+3) (5*a)%2=0) : Loss a c off P := by
  have h:Open a c k m P:=⟨f,q,x,t,b,e⟩
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨z,p,w⟩
  by_cases l : z≤3*a
  · exact Narrow.allLow s f ((q 0 (by omega)).mpr (by omega)) ((q 1 (by omega)).mpr (by omega))
      ((q _ (by omega)).mpr (by omega)) z l ⟨p,w⟩
  by_cases a' : z=3*a+1
  · subst z;exact ((h.yTurn s (by omega) (by omega) b).flip (by unfold D;omega)).reject ⟨p,w⟩
  by_cases u : 4*a<z
  · rcases t z p with y|y
    · rw [show z=4*a+1 by omega] at p w
      have m:=(q (m+1) (by omega)).mpr (by omega)
      have c:=h.through s (by omega) (by omega) m
        (by rw [pop0 (by intro z l u p;exact p.2 (by unfold D;omega))])
      exact (c.flip (by unfold D;omega)).reject ⟨p,w⟩
    exact (h.yTurn s y.1 y.2 p).reject ⟨p,w⟩
  by_cases v : 3*a+m<z
  · exact h.below s v (by omega) p ⟨p,w⟩
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤z)
  have :=(q i (by omega)).mp p
  exact h.zero s (by omega) (by omega) ⟨p,w⟩

#print axioms loss
end
end Screen.DuoPass.Stop
