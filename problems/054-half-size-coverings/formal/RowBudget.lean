import HalfBlocks
import HalfMoments
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod

/-! Separate charges pay for every target inside each large row, even if
another row also covers that target. No inference about shared costs is made. -/

open Finset

namespace BinaryCover

variable {P N : Type} [Fintype P] [AddCommGroup N] [Fintype N] [DecidableEq N]
    {k t : ℕ}

/-- Only the large rows are charged more than one in the minimal accounting. -/
def Separate (L : N → P → Bit) (k t : ℕ) (a : N × Bit → ℕ) : Prop :=
  ∀ n : N, n ≠ 0 → ∀ u : Bit, k < (side (L n) u).card →
    Serves (side (L n) u) k t (1 + a (n, u))

def extra (a : N × Bit → ℕ) : ℕ := ∑ n ∈ univ.erase (0 : N), (a (n, 0) + a (n, 1))

omit [Fintype N] [DecidableEq N] in
private theorem oneDirection (hp : Fintype.card P = 2 * k)
    (hk : t ≤ k) (L : N → P → Bit) (a : N × Bit → ℕ)
    (h : Separate L k t a) {n : N} (hn : n ≠ 0) :
    cubic t * overload k (L n) ^ 2 ≤ k ^ 2 * (a (n, 0) + a (n, 1)) := by
  have total := (sides (L n)).trans hp
  have each (u) (hu : k < (side (L n) u).card) :
      cubic t * ((side (L n) u).card - k) ^ 2 ≤ k ^ 2 * a (n, u) :=
    localCharge (h n hn u hu) hk (by omega) (by omega) (by
      rcases (show ∀ v : Bit, v = 0 ∨ v = 1 by decide) u with rfl | rfl <;> omega)
  unfold overload
  by_cases h₀ : k < (side (L n) 0).card
  · rw [Nat.sub_eq_zero_of_le (show (side (L n) 1).card ≤ k by omega), add_zero]
    exact (each 0 h₀).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  rw [Nat.sub_eq_zero_of_le (le_of_not_gt h₀), zero_add]
  by_cases h₁ : k < (side (L n) 1).card
  · exact (each 1 h₁).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  simp [Nat.sub_eq_zero_of_le (le_of_not_gt h₁)]

theorem separateLower (hp : Fintype.card P = 2 * k) (pos : 0 < k)
    (hk : t ≤ k) (L : N → P → Bit)
    (add : ∀ n m p, L (n + m) p = L n p + L m p)
    (a : N × Bit → ℕ) (h : Separate L k t a) :
    Fintype.card N * cubic t ≤ 2 * k * (cubic t + extra a) := by
  have zero (p : P) : L 0 p = 0 := by
    have hz := add 0 0 p
    rw [zero_add] at hz
    exact add_left_cancel (show L 0 p + L 0 p = L 0 p + 0 by rw [← hz, add_zero])
  have over : overload k (L 0) = k := by
    simp [overload, side, zero, hp, two_mul]
  have across : cubic t * (∑ n, overload k (L n) ^ 2) ≤ k ^ 2 * (cubic t + extra a) := by
    rw [← add_sum_erase _ _ (mem_univ (0 : N)), over, Nat.mul_add, Nat.mul_add,
      Nat.mul_comm (cubic t) (k ^ 2)]
    apply Nat.add_le_add_left
    unfold extra
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun n hn => oneDirection hp hk L a h (mem_erase.mp hn).1
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = cubic t * (Fintype.card N * k) := by ring
    _ ≤ cubic t * (2 * ∑ n, overload k (L n) ^ 2) :=
      Nat.mul_le_mul_left _ (energy hp L add)
    _ = 2 * (cubic t * ∑ n, overload k (L n) ^ 2) := by ring
    _ ≤ 2 * (k ^ 2 * (cubic t + extra a)) := Nat.mul_le_mul_left _ across
    _ = _ := by ring

/-- The finite cubic comparison on the dyadic scale. -/
theorem dyadicCharge {g m : ℕ} (hp : Fintype.card P = g * 2 ^ m)
    (hn : Fintype.card N = 2 ^ (m + g - 1)) (hg : 3 ≤ g) (hm : 1 ≤ m)
    (L : N → P → Bit)
    (add : ∀ n m p, L (n + m) p = L n p + L m p) (a : N × Bit → ℕ)
    (h : Separate L (g * 2 ^ (m - 1)) (m + g - 1) a) :
    2 ^ (g - 1) * cubic (m + g - 1) ≤ g * (cubic (m + g - 1) + extra a) := by
  have v : Fintype.card P = 2 * (g * 2 ^ (m - 1)) := by
    rw [hp, Nat.mul_left_comm 2, ← pow_succ', Nat.sub_add_cancel hm]
  have pos := Nat.mul_pos (show 0 < g by omega) (show 0 < 2 ^ (m - 1) from Nat.pow_pos (by decide))
  have bound := separateLower v pos (room hg hm) L add a h
  rw [hn, ← v, hp, show m + g - 1 = m + (g - 1) by omega, pow_add,
    Nat.mul_comm g (2 ^ m), Nat.mul_assoc, Nat.mul_assoc] at bound
  rw [show m + g - 1 = m + (g - 1) by omega]
  exact Nat.le_of_mul_le_mul_left bound (Nat.pow_pos (by decide))

end BinaryCover

/-! A budget is a witness consisting of responses and separate local covers.
Additivity alone guarantees that the rows cover all targets. -/

open Finset

namespace BinaryCover

variable {P N : Type} [Fintype P] [AddCommGroup N] [Fintype N] [DecidableEq N]
    {v k t E : ℕ}

def Within (v k t E : ℕ) (L : N → P → Bit) (a : N × Bit → ℕ) : Prop :=
  Fintype.card P = v ∧ Fintype.card N = 2 ^ t ∧
    (∀ n m p, L (n + m) p = L n p + L m p) ∧ Separate L k t a ∧ extra a ≤ E

def Budget (v k t E : ℕ) : Prop :=
  ∃ (P N : Type) (fp : Fintype P) (gn : AddCommGroup N) (fn : Fintype N)
    (dn : DecidableEq N) (L : N → P → Bit) (a : N × Bit → ℕ), @Within P N fp gn fn dn v k t E L a

theorem Budget.lower {m g : ℕ} (hg : 3 ≤ g) (hm : 1 ≤ m)
    (h : Budget (g * 2 ^ m) (g * 2 ^ (m - 1)) (m + g - 1) E) :
    2 ^ (g - 1) * cubic (m + g - 1) ≤ g * (cubic (m + g - 1) + E) := by
  obtain ⟨P, N, fp, gn, fn, dn, L, a, hp, hn, add, sep, le⟩ := h
  exact (dyadicCharge hp hn hg hm L add a sep).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left le _))

def indices (N : Type) [AddCommGroup N] [Fintype N] [DecidableEq N] : Finset (N × Bit) :=
  (univ.erase 0) ×ˢ univ

theorem index_iff (z : N × Bit) : z ∈ indices N ↔ z.1 ≠ 0 := by
  simp [indices]

omit [Fintype P] in
theorem indexCount (hn : Fintype.card N = 2 ^ t) :
    (indices N).card = 2 ^ (t + 1) - 2 := by
  rw [indices, card_product, card_erase_of_mem (mem_univ _), card_univ, card_univ,
    hn, show Fintype.card Bit = 2 from ZMod.card _, Nat.sub_mul, one_mul, pow_succ]

theorem totalPrice (a : N × Bit → ℕ) : ∑ z ∈ indices N, a z = extra a := by
  have h : (univ : Finset Bit) = {0, 1} := by decide
  rw [indices, sum_product, h]
  simp [extra]

theorem through (L : N → P → Bit) (hn : Fintype.card N = 2 ^ t)
    (add : ∀ n m p, L (n + m) p = L n p + L m p) (ht : 0 < t)
    (T : Finset P) (hT : T.card = t) :
    ∃ z ∈ indices N, T ⊆ side (L z.1) z.2 := by
  classical
  let test (z : N × Bit) (p : T) : Bit := L z.1 p.val - z.2
  have lt : Fintype.card (T → Bit) < Fintype.card (N × Bit) := by
    rw [Fintype.card_fun, Fintype.card_coe, hT, Fintype.card_prod, hn,
      show Fintype.card Bit = 2 from ZMod.card _]
    have hp : 0 < 2 ^ t := Nat.pow_pos (by decide)
    omega
  obtain ⟨x, y, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt test lt
  have diff (p) (hp : p ∈ T) : L (x.1 - y.1) p = x.2 - y.2 := by
    have he : L x.1 p - x.2 = L y.1 p - y.2 := congrFun eq ⟨p, hp⟩
    have hsub := add (x.1 - y.1) y.1 p
    rw [sub_add_cancel] at hsub
    calc
      _ = L x.1 p - L y.1 p := by rw [hsub, add_sub_cancel_right]
      _ = (L x.1 p - x.2) - (L y.1 p - y.2) + (x.2 - y.2) := by abel
      _ = _ := by rw [he, sub_self, zero_add]
  refine ⟨(x.1 - y.1, x.2 - y.2), (index_iff _).mpr ?_, ?_⟩
  · intro h
    have hy : x.1 = y.1 := sub_eq_zero.mp h
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < T.card by omega)
    have same : L x.1 p - x.2 = L y.1 p - y.2 := congrFun eq ⟨p, hp⟩
    rw [hy] at same
    exact ne (Prod.ext hy (sub_right_injective same))
  · exact fun p hp => mem_filter.mpr ⟨mem_univ _, diff p hp⟩

end BinaryCover

/-! The same indexed rows give both a budget and an ordinary covering.
Duplicate blocks need be used only once. -/

open Finset

namespace BinaryCover

variable {P N : Type} [Fintype P] [AddCommGroup N] [Fintype N] [DecidableEq N]
    {v k t E : ℕ}

/-- Restrict to a smaller population and pad each block locally. -/
theorem restrict {X : Type} {V U : Finset X} {b : ℕ}
    (h : Serves U k t b) (sub : V ⊆ U) (cap : k ≤ V.card) : Serves V k t b := by
  classical
  obtain ⟨A, size, spec, cov⟩ := h
  have pad (B : Finset X) (hb : B ∈ A) : ∃ C, B ∩ V ⊆ C ∧ C ⊆ V ∧ C.card = k :=
    exists_subsuperset_card_eq inter_subset_right
      ((card_le_card inter_subset_left).trans (spec B hb).2.le) cap
  choose! p inc inside width using pad
  refine ⟨A.image p, card_image_le.trans size, ?_, ?_⟩
  · intro C hc
    obtain ⟨B, hb, rfl⟩ := mem_image.mp hc
    exact ⟨inside B hb, width B hb⟩
  · intro T hT ht
    obtain ⟨B, hb, Tsub⟩ := cov T (hT.trans sub) ht
    exact ⟨p B, mem_image_of_mem p hb, (subset_inter Tsub hT).trans (inc B hb)⟩

theorem budgetOfRows {h e A : ℕ} (L : N → P → Bit)
    (hp : Fintype.card P = v) (hn : Fintype.card N = 2 ^ t)
    (add : ∀ n m p, L (n + m) p = L n p + L m p)
    (bad : Finset (N × Bit)) (count : bad.card ≤ A) (space : k + e ≤ v)
    (localCover : Bound (k + e) k t (1 + h))
    (sizes : ∀ z ∈ indices N, (side (L z.1) z.2).card ≤ k + e ∧
      (z ∉ bad → (side (L z.1) z.2).card ≤ k)) :
    Budget v k t (A * h) := by
  classical
  let a (z : N × Bit) := if z ∈ bad then h else 0
  refine ⟨P, N, inferInstance, inferInstance, inferInstance, inferInstance,
    L, a, hp, hn, add, ?_, ?_⟩
  · intro n h0 u hu
    obtain ⟨hl, ordinary⟩ := sizes (n, u) ((index_iff _).mpr h0)
    have hb : (n, u) ∈ bad := by
      by_contra hh
      exact (Nat.not_lt_of_ge (ordinary hh)) hu
    obtain ⟨Z, hz, _, he⟩ := exists_subsuperset_card_eq (subset_univ (side (L n) u))
      hl (by rw [card_univ, hp]; exact space)
    rw [show a (n, u) = h by simp [a, hb]]
    exact restrict (localCover Z he) hz hu.le
  · rw [← totalPrice]
    simp only [a, ← sum_filter, sum_const, Nat.nsmul_eq_mul]
    have sub : ((indices N).filter fun z => z ∈ bad) ⊆ bad := fun z hz => (mem_filter.mp hz).2
    exact Nat.mul_le_mul_right h ((card_le_card sub).trans count)

end BinaryCover
