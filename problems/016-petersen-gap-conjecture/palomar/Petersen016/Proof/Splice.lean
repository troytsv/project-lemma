module

public import Mathlib.Data.Nat.Basic

@[expose] public section

namespace PeriodicSplice

/-- Insert the first two entries of the common periodic prefix. -/
def insert2 {α : Type*} (w alt : ℕ → α) (i : ℕ) : α :=
  if i < 2 then alt i else w (i - 2)

theorem insert2_preserves_prefix {α : Type*} {W : ℕ} {w alt : ℕ → α}
    (period : ∀ i, alt (i + 2) = alt i)
    (hprefix : ∀ i < W + 2, w i = alt i) :
    ∀ i < W + 2, insert2 w alt i = alt i := by
  intro i hi
  by_cases h : i < 2
  · simp [insert2, h]
  · rw [insert2, ite_eq_right h, hprefix (i - 2) (by omega)]
    simpa only [show i - 2 + 2 = i by omega] using (period (i - 2)).symm

/-- Every forward window in the larger cyclic word already occurs in the old word. -/
theorem insert2_windows {α : Type*} {W n : ℕ} {w alt : ℕ → α}
    (hn : W + 2 ≤ n) (period : ∀ i, alt (i + 2) = alt i)
    (hprefix : ∀ i < W + 2, w i = alt i) :
    ∀ i < n + 2, ∃ j < n, ∀ t ≤ W,
      insert2 w alt ((i + t) % (n + 2)) = w ((j + t) % n) := by
  have common (k : ℕ) (hk : k < W + 2) : insert2 w alt k = w k :=
    (insert2_preserves_prefix period hprefix k hk).trans (hprefix k hk).symm
  intro i hi
  by_cases h : i < 2
  · refine ⟨i, by omega, ?_⟩
    intro t ht
    rw [Nat.mod_eq_of_lt (show i + t < n + 2 by omega),
        Nat.mod_eq_of_lt (show i + t < n by omega)]
    exact common _ (by omega)
  · refine ⟨i - 2, by omega, ?_⟩
    intro t ht
    by_cases hwrap : i + t < n + 2
    · rw [Nat.mod_eq_of_lt hwrap, Nat.mod_eq_of_lt (show i - 2 + t < n by omega),
          insert2, ite_eq_right (show ¬ i + t < 2 by omega),
          show i + t - 2 = i - 2 + t by omega]
    · have lhs : (i + t) % (n + 2) = i + t - (n + 2) := by
        rw [Nat.mod_eq_sub_mod (by omega : n + 2 ≤ i + t),
            Nat.mod_eq_of_lt (by omega : i + t - (n + 2) < n + 2)]
      have rhs : (i - 2 + t) % n = i + t - (n + 2) := by
        rw [Nat.mod_eq_sub_mod (by omega : n ≤ i - 2 + t),
            Nat.mod_eq_of_lt (by omega : i - 2 + t - n < n)]
        omega
      rw [lhs, rhs]
      exact common _ (by omega)

#print axioms insert2_preserves_prefix
#print axioms insert2_windows

end PeriodicSplice
