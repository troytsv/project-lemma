import Freeze

namespace Interval

noncomputable section
open Classical

def bit (P : Board) (x : Nat) : Nat := if P x then 1 else 0
def pop (P : Board) (l : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pop P l n + (if l≤n then bit P n else 0)

variable {P Q : Board} {l r x : Nat}

theorem digit (P : Board) (x : Nat) :
    (bit P x = 1 ∧ P x) ∨ (bit P x = 0 ∧ ¬P x) := by
  unfold bit
  split <;> simp_all

theorem bit1 (h : P x) : bit P x = 1 := ite_eq_left h
theorem bit0 (h : ¬P x) : bit P x = 0 := ite_eq_right h

theorem monoPop (P : Board) {s : Nat} (h : s≤r) : pop P l s ≤ pop P l r := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [pop]; omega

theorem pop0 (none : ∀ z, l≤z → z<r → ¬P z) : pop P l r = 0 := by
  induction r with
  | zero => rfl
  | succ n ih =>
    rw [pop,ih (by intro z u v; exact none z u (by omega))]
    split
    · rw [bit0 (none _ ‹l≤n› (by omega))]
    · rfl

theorem popfull (full : ∀ z, l≤z → z<r → P z) : pop P l r = r-l := by
  induction r with
  | zero => simp [pop]
  | succ n ih =>
    rw [pop,ih (by intro z u v; exact full z u (by omega))]
    split
    · rw [bit1 (full _ ‹l≤n› (by omega))]
      omega
    · omega

theorem popEq (h : ∀ z, l≤z → z<r → (P z ↔ Q z)) : pop P l r = pop Q l r := by
  induction r with
  | zero => rfl
  | succ n ih =>
    rw [pop,pop,ih (by intro z u v; exact h z u (by omega))]
    split
    · unfold bit
      rw [propext (h n ‹l≤n› (by omega))]
    · rfl

theorem popDrop (u : l≤x) (v : x<r) (p : P x)
    (h : ∀ z, l≤z → z<r → (Q z ↔ P z ∧ z≠x)) : pop Q l r + 1 = pop P l r := by
  induction r with
  | zero => omega
  | succ n ih =>
    rw [pop,pop,ite_eq_left (show l≤n by omega),ite_eq_left (show l≤n by omega)]
    by_cases e : x=n
    · subst x
      rw [bit1 p,bit0 (show ¬Q n from fun m => ((h _ u v).mp m).2 rfl)]
      have eq : pop Q l n = pop P l n := by
        apply popEq; intro z a b
        rw [h z a (by omega)]
        exact and_iff_left (by omega)
      omega
    · have eq : bit Q n = bit P n := by
        unfold bit
        rw [propext ((h n (by omega) (by omega)).trans (and_iff_left (Ne.symm e)))]
      have s := ih (by omega) (by intro z a b; exact h z a (by omega))
      omega

theorem popPoint (ne : pop P l r ≠ 0) : ∃ x, l≤x ∧ x<r ∧ P x := by
  apply Classical.byContradiction
  intro no
  exact ne (pop0 (fun z u v t => no ⟨z,u,v,t⟩))

theorem popSingle (u : l≤x) (v : x<r) (p : P x)
    (h : ∀ z, l≤z → z<r → P z → z=x) : pop P l r = 1 := by
  have d := popDrop (Q:=fun _ => False) u v p (by
    intro z a b; exact iff_of_false id (fun ⟨j,k⟩ => k (h z a b j)))
  rw [pop0 (fun _ _ _ t => t)] at d
  exact d.symm

theorem popOther (u : l≤x) (v : x<r) (p : P x) (k : pop P l r % 2 = 0) :
    ∃ y, l≤y ∧ y<r ∧ P y ∧ y≠x := by
  apply Classical.byContradiction; intro no
  have d := popSingle u v p (fun z a b j =>
    Classical.byContradiction fun e => no ⟨z,a,b,j,e⟩)
  omega

theorem popMin (ne : pop P l r ≠ 0) :
    ∃ x, l≤x ∧ x<r ∧ P x ∧ ∀ z, l≤z → z<x → ¬P z := by
  induction r with
  | zero => exact False.elim (ne rfl)
  | succ n ih =>
    by_cases e : pop P l n ≠ 0
    · obtain ⟨x,u,v,d,t⟩ := ih e
      exact ⟨x,u,by omega,d,t⟩
    obtain ⟨x,u,v,d⟩ := popPoint ne
    refine ⟨x,u,v,d,?_⟩
    intro z p q f
    have m := monoPop (l:=l) P (show z+1≤n by omega)
    rw [pop,ite_eq_left p,bit1 f] at m
    omega

end
end Interval

