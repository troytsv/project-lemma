module

public import Lemma040.C16Test

@[expose] public section

namespace Capacity16
set_option autoImplicit false

/- The remaining 26 bases, with k = 3,...,28. The largest, k = 29,
   is checked separately. All witnesses are literal lists in C16Data. -/
set_option maxHeartbeats 4000000 in
private theorem first_fits :
    (List.range 26).all (fun i => good (i + 3)) = true := by decide +kernel

theorem base_good (k : Nat) (hk : 3 ≤ k) (hu : k ≤ 29) :
    fit k (ordinary k) letters (seed k) = true := by
  by_cases endCase : k = 29
  · subst k
    exact last_fit
  have ok := List.all_eq_true.mp first_fits (k-3) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hk] at ok
  exact ok

/-- The step is for the unmodified target. In particular, 40 uses 43+93. -/
theorem ordinary_step (k : Nat) (hk : 3 ≤ k) :
    ordinary (k + 27) = ordinary k + 93 := by
  unfold ordinary
  have e : (k + 27) % 27 = k % 27 := by omega
  rw [e]
  split <;> omega

theorem ordinary_witness (k : Nat) (hk : 3 ≤ k) :
    ∃ xs, fit k (ordinary k) letters xs = true := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases small : k ≤ 29
    · exact ⟨seed k, base_good k hk small⟩
    have hlow : 3 ≤ k - 27 := by omega
    obtain ⟨xs, hx⟩ := ih (k-27) (by omega) hlow
    have hstep := fit_append hx packet_fit
    rw [← ordinary_step _ hlow, Nat.sub_add_cancel (show 27 ≤ k by omega)] at hstep
    exact ⟨xs ++ packet, hstep⟩

/-- For every capacity at least three, sixteen blocks suffice for the stated
    population. This asserts no upper bound on the possible population. -/
theorem lower : ∀ k : Nat, 3 ≤ k → ∃ B : Board (predicted k), Cover k B := by
  intro k hk
  by_cases h : k = 13
  · subst k
    exact certified special_clash special_fit
  · have matchSize : predicted k = ordinary k := by simp only [predicted, ordinary, h, ↓reduceIte]
    rw [matchSize]
    obtain ⟨xs, hx⟩ := ordinary_witness k hk
    exact certified shared_clash hx

end Capacity16
