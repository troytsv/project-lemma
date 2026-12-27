module

public import Proof.Stone

@[expose] public section

namespace Thin.Gem
open ThinWrap

variable {r : Int} {p q : V}

-- Only three directed diagonals occur. The increasing one uses a high
-- column. For the two others the source parity fixes the orientation.
private theorem stair_cases (hr : 3 ≤ r) (h : matrix r p ∧ source r p) :
    (p.1 < r ∧ p.2 < r ∧ ahead r p = (p.1+1,p.2+1) ∧
      stair r p = (p.1,p.2+(2*r+1))) ∨
    (p.1 < r ∧ 0 < p.2 ∧ (p.1+p.2)%2 = 0 ∧ ahead r p = (p.1+1,p.2-1) ∧
      stair r p = (p.1,p.2-1)) ∨
    (0 < p.1 ∧ p.2 < r ∧ (p.1+p.2)%2 = 1 ∧ ahead r p = (p.1-1,p.2+1) ∧
      stair r p = (p.1-1,p.2)) := by
  have upper (a : ahead r p = (p.1+1,p.2+1)) :
      stair r p = (p.1,p.2+(2*r+1)) := by
    simp only [stair,a,Prod.mk.injEq]
    split <;> omega
  have m := h.1
  unfold matrix at m
  have s := h.2
  by_cases re : r%2 = 0
  · rw [source,ite_eq_left re] at s
    have a : ahead r p = (p.1+1,p.2+1) := by rw [ahead,ite_eq_left re]
    exact .inl ⟨s.1,s.2,a,upper a⟩
  rw [source,ite_eq_right re] at s
  by_cases pe : (p.1+p.2)%2 = 0
  · rw [ite_eq_left pe] at s
    by_cases even : p.1%2 = 0
    · have a : ahead r p = (p.1+1,p.2+1) := by
        rw [ahead,ite_eq_right re,ite_eq_left pe]
        apply Prod.ext <;> dsimp only <;> omega
      exact .inl ⟨s,by omega,a,upper a⟩
    have a : ahead r p = (p.1+1,p.2-1) := by
      rw [ahead,ite_eq_right re,ite_eq_left pe]
      apply Prod.ext <;> dsimp only <;> omega
    refine .inr (.inl ⟨s,by omega,pe,a,?_⟩)
    simp only [stair,a,Prod.mk.injEq]
    split <;> omega
  rw [ite_eq_right pe] at s
  by_cases even : p.2%2 = 0
  · have a : ahead r p = (p.1-1,p.2+1) := by
      rw [ahead,ite_eq_right re,ite_eq_right pe]
      apply Prod.ext <;> dsimp only <;> omega
    refine .inr (.inr ⟨by omega,s,by omega,a,?_⟩)
    simp only [stair,a,Prod.mk.injEq]
    split <;> omega
  have a : ahead r p = (p.1+1,p.2+1) := by
    rw [ahead,ite_eq_right re,ite_eq_right pe]
    apply Prod.ext <;> dsimp only <;> omega
  exact .inl ⟨by omega,s,a,upper a⟩

theorem stair_data (hr : 3 ≤ r) (h : matrix r p ∧ source r p) :
    within r (stair r p) ∧ (stair r p).1 < r ∧ ¬ medial r (stair r p).2 ∧
      hop r (centre r p) (stair r p) ∧ hop r (centre r (ahead r p)) (stair r p) := by
  have m := h.1
  unfold matrix at m
  rcases stair_cases hr h with ⟨x,y,a,b⟩ | ⟨x,y,_,a,b⟩ | ⟨x,y,_,a,b⟩ <;>
    rw [a,b] <;> simp only [within,medial,hop,centre,gap] <;> omega

theorem stair_inj (hr : 3 ≤ r) (hp : matrix r p ∧ source r p)
    (hq : matrix r q ∧ source r q) (eq : stair r p = stair r q) : p = q := by
  have m := hp.1
  have n := hq.1
  unfold matrix at m n
  rcases stair_cases hr hp with ⟨x,y,_,a⟩ | ⟨x,y,k,_,a⟩ | ⟨x,y,k,_,a⟩ <;>
    rcases stair_cases hr hq with ⟨z,t,_,b⟩ | ⟨z,t,l,_,b⟩ | ⟨z,t,l,_,b⟩ <;>
    rw [a,b] at eq <;> simp only [Prod.mk.injEq] at eq <;> apply Prod.ext <;> omega

end Thin.Gem
