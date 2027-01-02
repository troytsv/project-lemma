import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-! The two binary linear maps used in the construction. -/

open Finset

namespace BinaryCover

abbrev Bit := ZMod 2

theorem coordinates {r d : ℕ} (hr : 0 < r) (hd : d ≤ r) :
    ∃ (f : (Fin d → Bit) →ₗ[Bit] GaloisField 2 r)
      (L : GaloisField 2 r →ₗ[Bit] Bit),
      Function.Injective f ∧ ∃ w, L w = 1 := by
  have hdim : Module.finrank Bit (GaloisField 2 r) = r :=
    GaloisField.finrank 2 hr.ne'
  have hle : Module.finrank Bit (Fin d → Bit) ≤ Module.finrank Bit (GaloisField 2 r) := by
    rw [Module.finrank_pi, Fintype.card_fin, hdim]
    exact hd
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp hle
  let e := Module.finBasisOfFinrankEq Bit (GaloisField 2 r) hdim
  let i : Fin r := ⟨0, hr⟩
  refine ⟨f, e.coord i, hf, e i, ?_⟩
  simp [Module.Basis.coord_apply]

private theorem flip : ∀ u v : Bit, (u + 1 = v ↔ u ≠ v) := by decide

/-- Translation by a solution at one exchanges the two fibres. -/
theorem half {K : Type} [Field K] [Fintype K] [Algebra Bit K]
    (L : K →ₗ[Bit] Bit) (hw : ∃ w, L w = 1) {a : K} (ha : a ≠ 0) (b : Bit) :
    2 * (univ.filter fun x : K => L (a * x) = b).card = Fintype.card K := by
  obtain ⟨w, hw⟩ := hw
  let P : K → Prop := fun x => L (a * x) = b
  let _ : DecidablePred P := fun x => inferInstanceAs (Decidable (L (a * x) = b))
  let u := a⁻¹ * w
  have hu : L (a * u) = 1 := by rw [show a * u = w from mul_inv_cancel_left₀ ha w, hw]
  have toggle (x : K) : P (x + u) ↔ ¬P x := by
    unfold P
    rw [mul_add, map_add, hu, flip]
  have he : (univ.filter P).card = (univ.filter fun x => ¬P x).card := by
    apply le_antisymm
    · refine card_le_card_of_injOn (fun x => x + u) ?_ (fun _ _ _ _ h => add_right_cancel h)
      intro x hx
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
      exact fun h => (toggle x).mp h hx
    · refine card_le_card_of_injOn (fun x => x + u) ?_ (fun _ _ _ _ h => add_right_cancel h)
      intro x hx
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
      exact (toggle x).mpr hx
  have h := card_filter_add_card_filter_not (s := univ) P
  rw [← he, card_univ] at h
  exact (two_mul _).trans h

end BinaryCover

/-! A second moment from counting agreements, including the zero direction.
Different people may have the same answer in every direction. -/

open Finset

namespace BinaryCover

variable {P N : Type} [Fintype P] [Fintype N] [AddCommGroup N]

def side (a : P → Bit) (u : Bit) := univ.filter fun p => a p = u

def overload (k : ℕ) (a : P → Bit) :=
  ((side a 0).card - k) + ((side a 1).card - k)

private theorem bits : ∀ b : Bit, b = 0 ∨ b = 1 := by decide

theorem sides (a : P → Bit) :
    (side a 0).card + (side a 1).card = Fintype.card P := by
  have h := card_filter_add_card_filter_not (s := univ) (fun p => a p = 0)
  have h1 : (univ.filter fun p => ¬a p = 0) = side a 1 := by
    ext p
    simp only [mem_filter, side, mem_univ, true_and]
    rcases bits (a p) with h0 | h0 <;> simp [h0]
  rw [h1, card_univ] at h
  exact h

private theorem moment {k : ℕ} (hp : Fintype.card P = 2 * k) (a : P → Bit) :
    (∑ p, ∑ q, if a p = a q then 1 else 0) = 2 * k ^ 2 + 2 * overload k a ^ 2 := by
  let f (p : P) := ∑ q, if a p = a q then (1 : ℕ) else 0
  have count (p) : f p = (side a (a p)).card := by
    unfold f side
    simp only [← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one]
    congr 1
    ext q
    simp [eq_comm]
  have hpair : (∑ p, f p) = (side a 0).card ^ 2 + (side a 1).card ^ 2 := by
    have split (p) : f p =
        (if a p = 0 then (side a 0).card else 0) +
        (if a p = 1 then (side a 1).card else 0) := by
      rcases bits (a p) with h | h <;> simp [count, h]
    simp only [split, sum_add_distrib, ← sum_filter, sum_const, Nat.nsmul_eq_mul, sq, side]
  change (∑ p, f p) = _
  rw [hpair]
  have sum := (sides a).trans hp
  unfold overload
  generalize (side a 0).card = x at *
  generalize (side a 1).card = y at *
  by_cases h : x ≤ k
  · rw [Nat.sub_eq_zero_of_le h, zero_add]
    have hx : y = k + (y - k) := by omega
    have hy : k = x + (y - k) := by omega
    nlinarith
  · rw [Nat.sub_eq_zero_of_le (show y ≤ k by omega), add_zero]
    have hx : x = k + (x - k) := by omega
    have hy : k = y + (x - k) := by omega
    nlinarith

omit [Fintype P] in
private theorem agree (L : N → P → Bit)
    (add : ∀ n m p, L (n + m) p = L n p + L m p) (p q : P) :
    Fintype.card N ≤ 2 * ∑ n, if L n p = L n q then 1 else 0 := by
  classical
  let A := univ.filter fun n => L n p = L n q
  let B := univ.filter fun n => L n p ≠ L n q
  have le : B.card ≤ A.card := by
    rcases B.eq_empty_or_nonempty with hb | ⟨w, hw⟩
    · simp [hb]
    have combine : ∀ a b c d : Bit, a ≠ b → c ≠ d → a + c = b + d := by decide
    refine card_le_card_of_injOn (fun n => n + w) ?_ (fun _ _ _ _ h => add_right_cancel h)
    intro n hn
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [add, add]
    exact combine _ _ _ _ (mem_filter.mp hn).2 (mem_filter.mp hw).2
  have h : A.card + B.card = Fintype.card N :=
    (card_filter_add_card_filter_not (s := univ) (fun n => L n p = L n q)).trans card_univ
  rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one]
  change _ ≤ 2 * A.card
  omega

theorem energy {k : ℕ} (hp : Fintype.card P = 2 * k)
    (L : N → P → Bit) (add : ∀ n m p, L (n + m) p = L n p + L m p) :
    Fintype.card N * k ≤ 2 * ∑ n, overload k (L n) ^ 2 := by
  classical
  let c (n : N) (p q : P) := if L n p = L n q then (1 : ℕ) else 0
  have lower (p q : P) : Fintype.card N + (if p = q then Fintype.card N else 0)
      ≤ 2 * ∑ n, c n p q := by
    by_cases he : p = q
    · subst q
      simp [c, two_mul]
    · rw [ite_eq_right he, add_zero]
      exact agree L add p q
  have bound : Fintype.card P * (Fintype.card P * Fintype.card N + Fintype.card N) ≤
      2 * (Fintype.card N * (2 * k ^ 2) + 2 * ∑ n, overload k (L n) ^ 2) := by
    calc
      _ = ∑ p : P, ∑ q : P,
          (Fintype.card N + if p = q then Fintype.card N else 0) := by
        simp [sum_add_distrib]
      _ ≤ ∑ p, ∑ q, 2 * ∑ n, c n p q :=
        sum_le_sum (fun p _ => sum_le_sum (fun q _ => lower p q))
      _ = 2 * ∑ n, ∑ p, ∑ q, c n p q := by
        simp only [← mul_sum]
        congr 1
        rw [sum_comm (s := (univ : Finset N)) (t := (univ : Finset P))]
        exact sum_congr rfl (fun p _ => sum_comm)
      _ = _ := by
        have h (n) : (∑ p, ∑ q, c n p q) = 2 * k ^ 2 + 2 * overload k (L n) ^ 2 :=
          moment hp (L n)
        simp only [h, sum_add_distrib, sum_const, Nat.nsmul_eq_mul, card_univ, ← mul_sum]
  rw [hp] at bound
  nlinarith

end BinaryCover
