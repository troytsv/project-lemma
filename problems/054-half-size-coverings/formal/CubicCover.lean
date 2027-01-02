import Realization
import BinaryGroups
import LocalCovers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite transfer and its disjoint-omission specialization. -/

open Finset

namespace BinaryCover

theorem transfer {M r d l h : ℕ}
    (hr : 0 < r) (hd : d ≤ r) (hm : 1 ≤ M) (hmr : M ≤ 2 ^ r) (hl : 2 ^ l ∣ M)
    (repair : Bound (M * 2 ^ (r - 1) + 2 ^ (r - 1)) (M * 2 ^ (r - 1)) (r + d + l) (1 + h)) :
    Budget (M * 2 ^ r) (M * 2 ^ (r - 1)) (r + d + l)
      (M * (2 ^ d - 1) * 2 ^ l * h) := by
  classical
  let K := GaloisField 2 r
  let _ : Fintype K := Fintype.ofFinite _
  have hc : Fintype.card K = 2 ^ r := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 r hr.ne'
  have hw : Fintype.card K = 2 * 2 ^ (r - 1) := by
    rw [hc, ← pow_succ', Nat.sub_add_cancel hr]
  have cap : M * 2 ^ (r - 1) + 2 ^ (r - 1) ≤ Fintype.card (Fin M × K) := by
    rw [Fintype.card_prod, Fintype.card_fin, hw, ← Nat.succ_mul, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨s⟩ : Nonempty (Fin M ↪ K) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin, hc]; exact hmr)
  obtain ⟨f, L, hf, nonzero⟩ := coordinates hr hd
  obtain ⟨c, bal⟩ := addresses hl
  have hn : Fintype.card ((Word d × K) × Word l) = 2 ^ (r + d + l) := by
    rw [Fintype.card_prod, Fintype.card_prod, words, words, hc, Nat.mul_comm (2^d), pow_add, pow_add]
  have hp : Fintype.card (Fin M × K) = M * 2 ^ r := by
    rw [Fintype.card_prod, Fintype.card_fin, hc]
  exact budgetOfRows (response f s L c) hp hn (response_add f s L c) (exceptions f s c)
    (exceptionCount f s c) (hp ▸ cap) repair (sizeLimit f s L c hf s.injective bal nonzero hw)

theorem finiteBound {M r d l : ℕ} (hr : 0 < r) (hd : d ≤ r)
    (ht : r + d + l ≤ M) (hmr : M ≤ 2 ^ r) (hl : 2 ^ l ∣ M) :
    Budget (M * 2 ^ r) (M * 2 ^ (r - 1)) (r + d + l)
      (M * (2 ^ d - 1) * 2 ^ l * (r + d + l)) :=
  transfer hr hd (by omega) hmr hl (omitOne (Nat.mul_le_mul_right _ ht))

end BinaryCover

/-! The dyadic choice of group size and an explicit range for the cubic bound. -/

namespace BinaryCover

private theorem twice_le (j : ℕ) : 2 * j ≤ 2 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    cases j with
    | zero => decide
    | succ j => omega

theorem groupChoice {m g : ℕ} (hg : 3 ≤ g) (hm : g + 3 ≤ m) :
    ∃ j : ℕ, 2 * j + (g - 1) ≤ m ∧
      m + g - 1 ≤ g * 2 ^ j ∧ g * 2 ^ j < 2 * (m + g - 1) := by
  let l := (m - (g - 1)) / 2
  have hl : 2 ≤ l := by unfold l; omega
  have hbig : m + g - 1 ≤ g * 2 ^ l := by
    have hstep : m + g - 1 ≤ 2 * l + 2 * g - 1 := by unfold l; omega
    have hmul : 2 * l + 2 * g ≤ g * (2 * l) := by
      nlinarith
    exact hstep.trans ((Nat.sub_le _ _).trans (hmul.trans (Nat.mul_le_mul_left g (twice_le l))))
  have hex : ∃ i : ℕ, m + g - 1 ≤ g * 2 ^ i := ⟨l, hbig⟩
  have hmin := Nat.find_min' hex hbig
  have hlow := Nat.find_spec hex
  have hlim : 2 * Nat.find hex + (g - 1) ≤ m := by unfold l at hmin; omega
  refine ⟨Nat.find hex, hlim, hlow, ?_⟩
  cases hj : Nat.find hex with
  | zero => simp only [pow_zero, mul_one]; omega
  | succ i =>
    have hprev : i < Nat.find hex := by omega
    have hsmall : ¬m + g - 1 ≤ g * 2 ^ i := Nat.find_min hex hprev
    rw [pow_succ, ← Nat.mul_assoc]
    omega

private theorem charge {g t M j a : ℕ} (ha : 2 ^ a < 2 ^ (g - 1)) (ht : 0 < t)
    (hM : M = g * 2 ^ j) (h : M < 2 * t) :
    g * (M * (2 ^ (g - 1 - a) - 1) * 2 ^ (a + j) * t) <
      4 * (2 ^ (g - 1) - 2 ^ a) * t ^ 3 := by
  have le : a ≤ g - 1 := by
    by_contra! hbad
    exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) hbad.le)) ha
  have eq : (2 ^ (g - 1 - a) - 1) * 2 ^ a = 2 ^ (g - 1) - 2 ^ a := by
    rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel le]
  calc
    _ = M ^ 2 * ((2 ^ (g - 1 - a) - 1) * 2 ^ a) * t := by
      rw [hM, pow_add]
      ring
    _ = M ^ 2 * (2 ^ (g - 1) - 2 ^ a) * t := by rw [eq]
    _ < (2 * t) ^ 2 * (2 ^ (g - 1) - 2 ^ a) * t := by
      have hsq : M ^ 2 < (2 * t) ^ 2 := Nat.pow_lt_pow_left h (by decide)
      exact Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right hsq (Nat.sub_pos_of_lt ha)) ht
    _ = _ := by ring

theorem dyadic {m g a : ℕ} (hg : 3 ≤ g) (hm : g + 3 ≤ m) (ha : 2 ^ a ∣ g) :
    ∃ E : ℕ, Budget (g * 2 ^ m) (g * 2 ^ (m - 1)) (m + g - 1) E ∧
      g * E < 4 * (2 ^ (g - 1) - 2 ^ a) * (m + g - 1) ^ 3 ∧
      Bound (g * 2 ^ m) (g * 2 ^ (m - 1)) (m + g - 1) (2 ^ (m + g) - 2 + E) := by
  obtain ⟨j, hj, low, lt⟩ := groupChoice hg hm
  let M := g * 2 ^ j
  let r := m - j
  let d := g - 1 - a
  let l := a + j
  have hg' : 2 ^ a < 2 ^ (g - 1) := (Nat.le_of_dvd (by omega) ha).trans_lt (powerGap hg)
  have le : a ≤ g - 1 := by
    by_contra! hbad
    exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) hbad.le)) hg'
  have hl : 2 ^ l ∣ M := by
    unfold l M
    rw [pow_add]
    exact Nat.mul_dvd_mul ha (dvd_refl _)
  have hr : 0 < r := by unfold r; omega
  have hd : d ≤ r := by unfold d r; omega
  have he : r + d + l = m + g - 1 := by unfold d r l; omega
  have ht : r + d + l ≤ M := by rw [he]; exact low
  have hmr : M ≤ 2 ^ r := by
    have hgg : g ≤ 2 ^ (g - 1) := (show g ≤ 2 * (g - 1) by omega).trans (twice_le _)
    have hM : M ≤ 2 ^ (g - 1 + j) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ hgg
    exact hM.trans (Nat.pow_le_pow_right (by decide) (by unfold r; omega))
  have hv : M * 2 ^ r = g * 2 ^ m := by
    rw [show M = g * 2 ^ j from rfl, Nat.mul_assoc, ← pow_add, show j + r = m by unfold r; omega]
  have hk : M * 2 ^ (r - 1) = g * 2 ^ (m - 1) := by
    rw [show M = g * 2 ^ j from rfl, Nat.mul_assoc, ← pow_add,
      show j + (r - 1) = m - 1 by unfold r; omega]
  have plan := finiteBound hr hd ht hmr hl
  rw [hv, hk, he] at plan
  refine ⟨_, plan, charge hg' (by omega) (show M = g * 2 ^ j from rfl) lt, ?_⟩
  exact (plan.near hg (by omega)).bound

end BinaryCover

/-! The 4,096-point comparison. A group has 512 people and a row
requiring repair has at most 2,304. -/

open Finset

namespace BinaryCover

theorem examplePlan : Budget 4096 2048 13 1792 :=
  transfer (M := 8) (r := 9) (d := 1) (l := 3) (h := 28)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (repair (b := 64) (by decide))

theorem exampleUpper : Bound 4096 2048 13 18174 := by
  exact (Budget.realize (k := 2048) examplePlan (by decide) (by decide)).bound

theorem exampleCharge {E : ℕ} (h : Budget 4096 2048 13 E) : 377 ≤ E := by
  have q := Budget.lower (g := 4) (m := 10) (by decide) (by decide) h
  rw [show cubic (10 + 4 - 1) = 377 from by decide] at q
  omega

theorem exampleLower {b : ℕ} (hc : Bound 4096 2048 13 b) : 16402 ≤ b := by
  let U := (univ : Finset (Fin 4096))
  have u : U.card = 4096 := by simp [U]
  obtain ⟨V, c, v, cv, one⟩ := link (hc U u) (by omega)
  obtain ⟨W, d, w, cw, two⟩ := link cv (by omega)
  obtain ⟨X, e, x, cx, three⟩ := link cw (by omega)
  obtain ⟨Y, f, y, cy, four⟩ := link cx (by omega)
  have sharp : 1023 ≤ f := by
    have hh := strictHalf cy (by omega) (by decide)
    omega
  rw [u] at one
  rw [show V.card = 4095 by omega] at two
  rw [show W.card = 4094 by omega] at three
  rw [show X.card = 4093 by omega] at four
  omega

end BinaryCover
