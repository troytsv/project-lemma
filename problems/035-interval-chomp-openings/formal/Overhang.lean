import Matched
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {u : Nat}

theorem noFourth (s : Params a c r m) (h : Ready a c m P) (u : t<m)
    (g : ¬top a P (m-1)) (p : cut a c P (a+(r+t)) x) : x<3*a := by
  have := s.length; have := s.cm; have := s.away; have := s.size
  apply Nat.lt_of_not_ge
  intro b
  apply g
  have := p.2
  exact readyClosed h _ p.1 (2*a+(m-1)) (by unfold D at *; omega)

theorem eave (s : Params a c r m) (h : Ready a c m P) (u : t<m) (t0 : 0<t)
    (d : m-1≤j) (k : j<r)
    (e : ∀ i, m-1≤i → i<j → ¬top a P i) :
    Line a c r m (j+1) t (drop2 a c P (j+1) (r+t)) ∧
    ∀ i, top a (drop2 a c P (j+1) (r+t)) i ↔ top a P i ∧ i≤j := by
  have := s.length; have := s.cm; have := s.away; have := s.size
  have bound (x) (p : drop2 a c P (j+1) (r+t) x) : x<2*a+r := by
    have p1 := p.1.2; have p2 := p.2
    by_cases w : j=m-1
    · unfold D at *; omega
    have := noFourth s h u (e _ (Nat.le_refl _) (by omega)) (x:=x) ⟨p.1.1,p2⟩
    unfold D at *; omega
  refine ⟨⟨makeBook s h (by omega) (by omega) ?_ bound,by omega,by omega,u⟩,?_⟩
  · omega
  intro i
  refine ⟨fun p => ⟨p.1.1,?_⟩,fun p => ⟨⟨p.1,?_⟩,?_⟩⟩
  · have := bound (2*a+i) p; have := p.1.2; unfold D at *; omega
  all_goals have := p.2; unfold D; omega

theorem riseCount (s : Params a c r m) (d : m-1≤j) (k : j<r) (t : top a P j)
    (e : ∀ i, m-1≤i → i<j → ¬top a P i)
    (g : ∀ i, top a Q i ↔ top a P i ∧ i≤j) :
    num a Q=pop (top a P) 0 (m-1)+1 := by
  rw [num,Gap.add _ (j:=m-1) (by omega) (by have := s.length; omega)]
  congr 1
  · exact popEq fun i _ l => by rw [g,and_iff_left (by omega)]
  apply popSingle d (Nat.lt_trans k s.rd) ((g j).mpr ⟨t,Nat.le_refl _⟩)
  intro i l _ p
  have u := (g i).mp p
  exact Nat.le_antisymm u.2 (Nat.le_of_not_gt fun f => e i l f u.1)
end
end Layers
