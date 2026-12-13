import Global
import Physical

namespace BalaPilot
open Finset

private theorem unroll (t : ℕ) (c : ℤ) (n : ℕ) :
    original t c n = row (c^t) c n := by
  simp only [original, row, weight, ← pow_mul, ← pow_add]

theorem triangle_iff (N : ℕ) (q : ℤ) (m e : ℕ) (hN : 0 < N) (he : 0 < e) :
    (∀ n, m < n →
      (∑ k ∈ range (n+e), (1+q)^(k*(k+1)/2) * ∏ j ∈ Ico (k+1) (n+e), ((1+q)^j-1)) ≡
      (∑ k ∈ range n, (1+q)^(k*(k+1)/2) * ∏ j ∈ Ico (k+1) n, ((1+q)^j-1))
        [ZMOD (N : ℤ)]) ↔
    discarded 1 N (1+q) ≤ m ∧ period 1 N (1+q) ∣ e := by
  simpa only [unroll, pow_one, row, wt] using global_iff 1 N (1+q) m e (by decide) hN he

theorem square_iff (N : ℕ) (q : ℤ) (m e : ℕ) (hN : 0 < N) (he : 0 < e) :
    (∀ n, m < n →
      (∑ k ∈ range (n+e), (1+q)^(k^2) * ∏ j ∈ Ico (k+1) (n+e), ((1+q)^(2*j)-1)) ≡
      (∑ k ∈ range n, (1+q)^(k^2) * ∏ j ∈ Ico (k+1) n, ((1+q)^(2*j)-1))
        [ZMOD (N : ℤ)]) ↔
    discarded 2 N (1+q) ≤ m ∧ period 2 N (1+q) ∣ e := by
  simpa only [unroll, row, ws, ← pow_mul] using global_iff 2 N (1+q) m e (by decide) hN he

theorem sharp (t N : ℕ) (c : ℤ) (ht : 0 < t) (hN : 0 < N) :
    0 < period t N c ∧
    (∀ n, discarded t N c < n →
      original t c (n+period t N c) ≡ original t c n [ZMOD (N : ℤ)]) ∧
    (∀ m e, 0 < e → (∀ n, m < n →
        original t c (n+e) ≡ original t c n [ZMOD (N : ℤ)]) →
      discarded t N c ≤ m ∧ period t N c ≤ e) := by
  have pos := period_pos t N c
  refine ⟨pos,(global_iff t N c _ _ ht hN pos).mpr ⟨le_rfl,dvd_rfl⟩,?_⟩
  intro m e he h
  obtain ⟨s,d⟩ := (global_iff t N c m e ht hN he).mp h
  exact ⟨s,Nat.le_of_dvd he d⟩

#print axioms triangle_iff
#print axioms square_iff
#print axioms sharp
end BalaPilot
