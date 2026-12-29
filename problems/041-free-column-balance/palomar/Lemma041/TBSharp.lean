module

public import Lemma041.TBMin

@[expose] public section

/-! A matching reduced instance for every possible test minimum from six on. -/

namespace TestGraph.Bip

def small (N : ℕ) : ℕ := if N = 6 then 2 else (N - 1) / 3
def large (N : ℕ) : ℕ := N - small N

def family (N : ℕ) : Edge (small N) (large N) → Finset (Vertex (small N) (large N)) :=
  ends (small N) (large N)

theorem sizes (N : ℕ) (h : 6 ≤ N) :
    2 ≤ small N ∧ small N ≤ large N ∧ small N + large N = N ∧
      min (small N) (large N - small N - 1) = (N - 1) / 3 := by
  unfold large small
  split <;> omega

theorem sharp (N : ℕ) (h : 6 ≤ N) :
    Good (family N) ∧ Reduced (family N) ∧ (∀ i, Free (family N) i ↔ i = none) ∧
      Ordinary (family N) N ∧ BalancedMin (family N) (N + (N - 1) / 3) := by
  obtain ⟨ha, hab, hs, pay⟩ := sizes N h
  have g := good ha hab (by omega)
  have ho := ordinary_min g
  have hb := balanced_min g hab
  rw [hs] at ho
  rw [hs, pay] at hb
  exact ⟨g, reduced g, free_iff g, ho, hb⟩

theorem six :
    Good (ends 2 4) ∧ Reduced (ends 2 4) ∧ (∀ i, Free (ends 2 4) i ↔ i = none) ∧
      Ordinary (ends 2 4) 6 ∧ BalancedMin (ends 2 4) 7 :=
  sharp 6 (by decide)

theorem six_gap :
    (∃ A : Fin 6 → Row (Fin 2 × Fin 4), Valid (ends 2 4) A) ∧
    (∀ A : Fin 6 → Row (Fin 2 × Fin 4), Valid (ends 2 4) A → ¬ Balanced A) ∧
    (∃ A : Fin 7 → Row (Fin 2 × Fin 4), Valid (ends 2 4) A ∧ Balanced A) := by
  obtain ⟨_, _, _, ho, hb⟩ := six
  exact ⟨ho.1, fun A hv h => (by decide : ¬ 7 ≤ 6) (hb.2 6 A hv h), hb.1⟩

end TestGraph.Bip
