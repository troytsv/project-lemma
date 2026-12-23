module

public import Lemma031.Lower78
public import Lemma031.Clone78

@[expose] public section

open Finset
namespace Stars15.Small

open Inverse

/-- Only four capacities miss the density test at the first integer
    above the formula. -/
theorem ratio {v k : ℕ} (hk : 2 ≤ k) (above : target k < v)
    (h3 : k ≠ 3) (h6 : k ≠ 6) (h7 : k ≠ 7) (h12 : k ≠ 12) :
    87*k ≤ 26*v := by
  by_cases many : 22 ≤ k
  · have close : 27*k ≤ 8*target k + 13 := by unfold target; omega
    omega
  unfold target at above
  interval_cases k <;> norm_num at above ⊢ <;> omega

theorem upper {v k : ℕ} (fit : Fits 15 v k) (h3 : k ≠ 3) (h6 : k ≠ 6)
    (h7 : k ≠ 7) (h12 : k ≠ 12) : v ≤ answer k := by
  unfold answer
  split
  · next small => exact tiny small fit
  split
  · next eq =>
      subst k
      by_contra! bad
      exact exclude87 (restrict fit bad)
  by_contra! above
  exact above.not_ge (integer_bound (by omega) (ratio (by omega) above h3 h6 h7 h12) fit)

/-- Independent of either small published case. -/
theorem spectrum (k v : ℕ) (h3 : k ≠ 3) (h6 : k ≠ 6) (h7 : k ≠ 7) (h12 : k ≠ 12) :
    Fits 15 v k ↔ v ≤ answer k :=
  ⟨fun h => upper h h3 h6 h7 h12, fun hv => restrict (lower k) hv⟩

theorem from_thirteen (k v : ℕ) (hk : 13 ≤ k) :
    Fits 15 v k ↔ v ≤ (if k = 26 then 86 else target k) := by
  rw [spectrum k v (by omega) (by omega) (by omega) (by omega),answer,ite_eq_right (by omega)]

/-- The two external inputs are exactly the indexed capacity versions of
    the lower bounds in Papers 002 and 027. -/
theorem complete
    (forty : ¬ Fits 15 40 12) (twentyThree : ¬ Fits 15 23 7) (k v : ℕ) :
    Fits 15 v k ↔ v ≤ answer k := by
  refine ⟨?_,fun le => restrict (lower k) le⟩
  intro h
  by_cases a : k = 3
  · subst k
    change v ≤ 9
    by_contra! big
    exact forty (clone (v := 10) 4 (by decide) (restrict h big))
  by_cases b : k = 6
  · subst k
    change v ≤ 19
    by_contra! big
    exact forty (clone (v := 20) 2 (by decide) (restrict h big))
  by_cases c : k = 7
  · subst k
    change v ≤ 22
    by_contra! big
    exact twentyThree (restrict h big)
  by_cases d : k = 12
  · subst k
    change v ≤ 39
    by_contra! big
    exact forty (restrict h big)
  exact upper h a b c d

theorem least_start (K : ℕ) :
    (∀ k, K ≤ k → ∀ v, Fits 15 v k ↔ v ≤ target k) ↔ 27 ≤ K := by
  constructor
  · intro h
    by_contra! bad
    exact exclude87 ((h 26 (by omega) 87).mpr (by decide))
  intro hk k big v
  rw [from_thirteen k v (by omega),ite_eq_right (by omega : k ≠ 26)]

end Stars15.Small
