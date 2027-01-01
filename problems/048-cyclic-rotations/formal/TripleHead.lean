import TripleBasics

/-! The last nonzero difference has a unique zero phase on a covering check. -/
namespace TriplePeriod
open Module Finset

variable {n M r i : ℕ}

abbrev Check (n : ℕ) := Word n →ₗ[Bit] Bit

/-- Shifted spikes, using the same direction as the coverage predicate. -/
def probe (n r s : ℕ) : Word n := (D n ^ r) (move s (spike n 0))

theorem probe_add (s j : ℕ) :
    probe n r (s+j) = move s (probe n r j) := by
  rw [probe, probe, move_add, D_move]

theorem expandSpikes [NeZero n] (x : Word n) :
    x = ∑ j : ZMod n, (x j) • move (-j).val (spike n 0) := by
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp [spike]
  · intro j _ h
    have e : i + -j ≠ 0 := by
      rw [← sub_eq_add_neg]
      exact sub_ne_zero.mpr (Ne.symm h)
    simp [spike, e]
  · simp

theorem spike_detects [NeZero n] {f : Check n} {x : Word n}
    (nz : f ((D n ^ r) x) ≠ 0) :
    ∃ s : ℕ, f (probe n r s) ≠ 0 := by
  by_contra! hn
  apply nz
  rw [expandSpikes x, map_sum, map_sum]
  apply sum_eq_zero
  intro j _
  rw [map_smul, map_smul, show f ((D n ^ r) (move (-j).val (spike n 0))) = 0 from hn _, smul_zero]

theorem hitZero {U : Submodule Bit (Word n)} (cov : Covers U)
    {f : Check n} (hf : f ∈ U.dualAnnihilator) (x : Word n) :
    ∃ s, f (move s x) = 0 := by
  obtain ⟨s, h⟩ := cov x
  exact ⟨s, (Submodule.mem_dualAnnihilator f).mp hf _ h⟩

theorem bit_cancel {a b : Bit} (h : a+b = 0) : a = b :=
  add_right_cancel (h.trans (bit_self b).symm)

theorem period3 {f : Check n} (hi : ∀ x : Word n, f ((D n ^ (r+1)) x) = 0)
    (s : ℕ) : f (probe n r s) = f (probe n r (s % 3)) := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases h : s < 3
    · rw [Nat.mod_eq_of_lt h]
    have w := hi (move (s - 3) (spike n 0))
    rw [D_succ, map_add] at w
    calc
      _ = f (probe n r (3 + (s-3))) := by rw [show 3 + (s-3) = s by omega]
      _ = f (probe n r (s-3)) := by rw [probe_add]; exact bit_cancel w
      _ = _ := by rw [ih (s-3) (by omega), show (s-3)%3 = s%3 by omega]

structure Head (f : Check n) (r i : ℕ) : Prop where
  small : i < 3
  gone : ∀ j, r < j → ∀ x : Word n, f ((D n ^ j) x) = 0
  zero : ∀ s : ℕ, f (probe n r s) = 0 ↔ s % 3 = i

theorem Head.one {f : Check n} (h : Head f r i) :
    f (probe n r (i+1)) = 1 := by
  apply (bit_cases _).resolve_left
  rw [h.zero]
  have := h.small
  omega

private theorem one_phase (y : ℕ → Bit) (per : ∀ s, y s = y (s%3))
    (nonempty : ∃ s, y s ≠ 0) (even : ∃ s, y s + y (s+1) + y (s+2) = 0) :
    ∃ i, i < 3 ∧ ∀ s, y s = 0 ↔ s%3 = i := by
  obtain ⟨b, hb⟩ := even
  rw [per b, per (b+1), per (b+2)] at hb
  have tr (s : ℕ) : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  obtain ⟨a, ha⟩ := nonempty
  rw [per a] at ha
  have nz : ¬ (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0) := by
    rintro ⟨h0, h1, h2⟩
    rcases tr a with e|e|e <;> simp [e,h0,h1,h2] at ha
  have par : y 0 + y 1 + y 2 = 0 := by
    rcases tr b with e|e|e
    · rwa [e, show (b+1)%3=1 by omega, show (b+2)%3=2 by omega] at hb
    · rw [e, show (b+1)%3=2 by omega, show (b+2)%3=0 by omega] at hb
      rw [add_assoc, add_comm (y 0)]; exact hb
    · rw [e, show (b+1)%3=0 by omega, show (b+2)%3=1 by omega] at hb
      rw [add_assoc] at hb
      rw [add_comm]; exact hb
  have base : ∃ i, i < 3 ∧ (y 0 = 0 ↔ 0 = i) ∧ (y 1 = 0 ↔ 1 = i) ∧
      (y 2 = 0 ↔ 2 = i) := by
    have aux : ∀ u v w : Bit, ¬ (u = 0 ∧ v = 0 ∧ w = 0) → u+v+w = 0 →
        ∃ i : Fin 3, (u = 0 ↔ 0 = i.val) ∧ (v = 0 ↔ 1 = i.val) ∧
          (w = 0 ↔ 2 = i.val) := by decide
    obtain ⟨i,hi⟩ := aux _ _ _ nz par
    exact ⟨i.val, i.isLt, hi⟩
  obtain ⟨i, small, u, v, w⟩ := base
  refine ⟨i, small, ?_⟩
  intro s
  rw [per]
  rcases tr s with e|e|e
  · rw [e]; exact u
  · rw [e]; exact v
  · rw [e]; exact w

theorem findHead [NeZero n] (p : Period n M) {U : Submodule Bit (Word n)}
    (cov : Covers U) {f : Check n} (hf : f ∈ U.dualAnnihilator) (nz : f ≠ 0) :
    ∃ r i, r < M ∧ Head f r i := by
  obtain ⟨r, lt, ⟨z,hz⟩, stop⟩ := lastIndex p f nz
  have hz3 : ∃ s, f (probe n r s) + f (probe n r (s+1)) + f (probe n r (s+2)) = 0 := by
    obtain ⟨s,h⟩ := hitZero cov hf (probe n r 0 + probe n r 1 + probe n r 2)
    simp only [map_add, ← probe_add, Nat.add_zero] at h
    exact ⟨s,h⟩
  obtain ⟨i, bound, hi⟩ := one_phase (fun s => f (probe n r s))
    (period3 (stop (r+1) (by omega))) (spike_detects hz) hz3
  exact ⟨r,i,lt,bound,stop,hi⟩

end TriplePeriod
