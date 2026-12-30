import PPSpec
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-! The example from Li, Ling, Sun and Zhu, Lemma 3.1. The same witness
works at every shorter length by an embedding of the positions. -/

namespace PrimePowerSum

open Finset

variable {r n N : ℕ}

private abbrev Deck (r n : ℕ) := Bool × Fin r × Fin (n - 1)

private abbrev hit (e : Fin N ↪ Deck r n) (sign : Bool) (j : Fin r) (i : Fin N) : Prop :=
  (e i).1 = sign ∧ (e i).2.1 = j

private theorem copies (e : Fin N ↪ Deck r n) (s : Finset (Fin N))
    (sign : Bool) (j : Fin r) [DecidablePred (hit e sign j)] :
    (s.filter (hit e sign j)).card ≤ n - 1 := by
  have hcard : (univ : Finset (Fin (n - 1))).card = n - 1 := by simp
  refine le_trans (card_le_card_of_injOn (fun i => (e i).2.2) (fun _ _ => mem_univ _) ?_) hcard.le
  intro i hi k hk hik
  obtain ⟨hsi, hji⟩ := (mem_filter.mp hi).2
  obtain ⟨hsk, hjk⟩ := (mem_filter.mp hk).2
  exact e.injective (Prod.ext (hsi.trans hsk.symm) (Prod.ext (hji.trans hjk.symm) hik))

theorem below (hn : 1 < n) (hN : N ≤ 2 * (r * (n - 1))) : ¬ Forces r n N := by
  classical
  have hc : Fintype.card (Fin N) ≤ Fintype.card (Deck r n) := by
    simpa [Deck, Fintype.card_prod] using hN
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let a : Fin N → Fin r → ℤ := fun i j =>
    (if hit e true j i then 1 else 0) - (if hit e false j i then 1 else 0)
  have hadm : ∀ i, ∃ j, ¬ ((n : ℤ) ∣ a i j) := by
    intro i
    refine ⟨(e i).2.1, ?_⟩
    have hu : (a i (e i).2.1).natAbs = 1 := by
      cases h : (e i).1 <;> simp [a, hit, h]
    intro hd
    have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [hu, Int.natAbs_natCast]; exact hn)
    rw [he, Int.natAbs_zero] at hu
    exact Nat.zero_ne_one hu
  have hsmall : ∀ s : Finset (Fin N), ∀ j, (∑ i ∈ s, a i j).natAbs < (n : ℤ).natAbs := by
    intro s j
    have sep : ∀ x y : ℕ, x ≤ n - 1 → y ≤ n - 1 →
        ((x : ℤ) - y).natAbs < n := by
      intro x y hx hy
      omega
    dsimp only [a]
    rw [sum_sub_distrib, sum_boole, sum_boole, Int.natAbs_natCast]
    exact sep _ _ (copies e s true j) (copies e s false j)
  intro hf
  obtain ⟨s, _, hzero, j, hne⟩ := hf a hadm
  apply hne
  rw [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hzero j) (hsmall s j)]
  exact dvd_zero _

end PrimePowerSum
