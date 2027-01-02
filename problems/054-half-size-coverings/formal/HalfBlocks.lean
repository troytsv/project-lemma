import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Basic

/-! A bound means a family of at most the stated size, with exact block size.
The ground set can itself be a row of a larger construction. -/

open Finset

namespace BinaryCover

def Serves {X : Type} (U : Finset X) (k t b : ℕ) : Prop :=
  ∃ A : Finset (Finset X), A.card ≤ b ∧
    (∀ B ∈ A, B ⊆ U ∧ B.card = k) ∧
    ∀ T : Finset X, T ⊆ U → T.card = t → ∃ B ∈ A, T ⊆ B

def Bound (v k t b : ℕ) : Prop :=
  ∀ {X : Type} (U : Finset X), U.card = v → Serves U k t b

theorem transport {P : Type} [Fintype P] {v k t b : ℕ}
    (hp : Fintype.card P = v) (hs : Serves (univ : Finset P) k t b) :
    Bound v k t b := by
  classical
  intro X U hv
  let e : P ≃ U := Fintype.equivOfCardEq (by rw [hp, Fintype.card_coe, hv])
  let f : P → X := fun x => e x
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have hi : U ⊆ univ.image f := by
    intro y hy
    obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
    exact mem_image.mpr ⟨x, mem_univ _, congrArg Subtype.val hx⟩
  obtain ⟨A, ha, blocks, cov⟩ := hs
  refine ⟨A.image (fun B => B.image f), card_image_le.trans ha, ?_, ?_⟩
  · intro D hd
    obtain ⟨B, hb, rfl⟩ := mem_image.mp hd
    refine ⟨?_, (card_image_of_injective B hf).trans (blocks B hb).2⟩
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact (e x).property
  · intro T ht hc
    obtain ⟨R, hr, rfl⟩ := subset_image_iff.mp (ht.trans hi)
    rw [card_image_of_injective R hf] at hc
    obtain ⟨B, hb, sub⟩ := cov R hr hc
    exact ⟨B.image f, mem_image.mpr ⟨B, hb, rfl⟩, image_mono f sub⟩

end BinaryCover

/-! One step of the incidence bound and its strict integer consequence. -/

open Finset

namespace BinaryCover

variable {X : Type} {U : Finset X} {k t b : ℕ}

/-- Linking at a least-frequent point gives a smaller covering. -/
theorem link (hc : Serves U k (t + 1) b) (hu : 0 < U.card) :
    ∃ (V : Finset X) (c : ℕ), V.card + 1 = U.card ∧
      Serves V (k - 1) t c ∧ U.card * c ≤ k * b := by
  classical
  obtain ⟨A, ha, hk, cov⟩ := hc
  let F (x : X) := A.filter fun B => x ∈ B
  have total : ∑ x ∈ U, (F x).card ≤ k * b := by
    calc
      _ = ∑ x ∈ U, ∑ B ∈ A, if x ∈ B then 1 else 0 := by
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_filter]
        simp [F]
      _ = ∑ _B ∈ A, k := by
        rw [sum_comm]
        refine sum_congr rfl fun B hB => ?_
        have he : U.filter (fun x => x ∈ B) = B := by
          ext x
          exact mem_filter.trans ⟨And.right, fun hx => ⟨(hk B hB).1 hx, hx⟩⟩
        rw [← sum_filter, he]
        simp [(hk B hB).2]
      _ ≤ k * b := by rw [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]; exact Nat.mul_le_mul_left _ ha
  obtain ⟨x, hx, least⟩ := exists_min_image U (fun x => (F x).card) (card_pos.mp hu)
  refine ⟨U.erase x, (F x).card, card_erase_add_one hx, ?_, ?_⟩
  · refine ⟨(F x).image (fun B => B.erase x), card_image_le, ?_, ?_⟩
    · intro D hd
      obtain ⟨B, hb, rfl⟩ := mem_image.mp hd
      obtain ⟨hB, hin⟩ := mem_filter.mp hb
      exact ⟨erase_subset_erase x (hk B hB).1,
        (card_erase_of_mem hin).trans (congrArg (· - 1) (hk B hB).2)⟩
    · intro T hT ht
      have nx : x ∉ T := fun he => notMem_erase _ _ (hT he)
      have sub : insert x T ⊆ U := insert_subset hx (hT.trans (erase_subset _ _))
      obtain ⟨B, hb, hB⟩ := cov _ sub (by rw [card_insert_of_notMem nx, ht])
      have hi : B ∈ F x := mem_filter.mpr ⟨hb, hB (mem_insert_self _ _)⟩
      refine ⟨_, mem_image.mpr ⟨_, hi, rfl⟩, ?_⟩
      exact fun y hy => mem_erase.mpr ⟨(mem_erase.mp (hT hy)).1, hB (mem_insert_of_mem hy)⟩
  · calc
      _ = ∑ _y ∈ U, (F x).card := by rw [sum_const, Nat.nsmul_eq_mul]
      _ ≤ _ := (sum_le_sum least).trans total

theorem nonempty (hc : Serves U k t b) (ht : t ≤ U.card) : 1 ≤ b := by
  obtain ⟨A, ha, _, cov⟩ := hc
  obtain ⟨T, sub, eq⟩ := exists_subset_card_eq ht
  obtain ⟨B, hB, _⟩ := cov T sub eq
  exact (card_pos.mpr ⟨B, hB⟩).trans_le ha

end BinaryCover

/-! The integer lower comparison from Morello, Theorem 1. -/

open Finset

namespace BinaryCover

variable {X : Type} {U : Finset X} {k t b : ℕ}

theorem strictHalf (hc : Serves U k t b) (h : 2 * k < U.card) (ht : t ≤ k) :
    2 ^ (t + 1) ≤ b + 1 := by
  classical
  induction t generalizing k b U with
  | zero =>
    have hp := nonempty hc (Nat.zero_le _)
    omega
  | succ t ih =>
    obtain ⟨V, c, hv, cov, hb⟩ := link hc (by omega)
    have lo := ih cov (by omega) (by omega)
    have hp : 0 < c := nonempty cov (by omega)
    have lt : 2 * c < b := by
      suffices k * (2 * c) < k * b from Nat.lt_of_mul_lt_mul_left this
      nlinarith [Nat.mul_lt_mul_of_pos_right h hp]
    rw [pow_succ _ (t + 1)]
    omega

/-- The second link needs one more block than the elementary strict-half bound. -/
theorem lower (hc : Serves U k t b) (v : U.card = 2 * k)
    (ht : 2 ≤ t) (hk : t ≤ k) (hp : k < 2 ^ (t - 1)) :
    2 ^ (t + 1) ≤ b := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 + 1 := ⟨t - 2, by omega⟩
  rw [Nat.add_sub_cancel] at hp
  obtain ⟨V, c, hv, hvC, bc⟩ := link hc (by omega)
  obtain ⟨W, d, hw, hwC, cd⟩ := link hvC (by omega)
  have low := strictHalf hwC (by omega) (by omega)
  have cc : 2 * d + 2 ≤ c := by
    have rel : V.card = 2 * (k - 1) + 1 := by omega
    have plus : k - 1 < d := by omega
    rw [rel] at cd
    by_contra! h
    have bad := Nat.mul_le_mul_left (k - 1) (show c ≤ 2 * d + 1 by omega)
    nlinarith
  have bc' : 2 * c ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    rw [v] at bc
    nlinarith
  rw [pow_succ _ (s + 1 + 1), pow_succ _ (s + 1)]
  omega

theorem powerGap {g : ℕ} (hg : 3 ≤ g) : g < 2 ^ (g - 1) := by
  induction g, hg using Nat.le_induction with
  | base => decide
  | succ g h ih =>
    rw [show g + 1 - 1 = g - 1 + 1 by omega, pow_succ]
    omega

theorem room {m g : ℕ} (hg : 3 ≤ g) (hm : 1 ≤ m) :
    m + g - 1 ≤ g * 2 ^ (m - 1) := by
  have aux : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have h := aux (m - 1)
  rw [Nat.sub_add_cancel hm] at h
  have le := Nat.mul_le_mul_right (m - 1) (show 1 ≤ g by omega)
  rw [one_mul, Nat.mul_sub, mul_one] at le
  have lo : g ≤ g * m := by simpa using Nat.mul_le_mul_left g hm
  have target : m + g - 1 ≤ g * m := by omega
  exact target.trans (Nat.mul_le_mul_left g h)

theorem baseline {m g : ℕ} (hg : 3 ≤ g) (hm : 1 ≤ m)
    (hc : Bound (g * 2 ^ m) (g * 2 ^ (m - 1)) (m + g - 1) b) :
    2 ^ (m + g) ≤ b := by
  let U := (univ : Finset (Fin (g * 2 ^ m)))
  have card : U.card = g * 2 ^ m := by simp [U]
  have eq : U.card = 2 * (g * 2 ^ (m - 1)) := by
    rw [card, Nat.mul_left_comm 2, ← pow_succ', Nat.sub_add_cancel hm]
  have hp : g * 2 ^ (m - 1) < 2 ^ (m + g - 1 - 1) := by
    rw [show m + g - 1 - 1 = g - 1 + (m - 1) by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (powerGap hg) (Nat.pow_pos (by decide))
  have h := lower (hc U card) eq (by omega) (room hg hm) hp
  rwa [Nat.sub_add_cancel (show 1 ≤ m + g by omega)] at h

end BinaryCover

/-! A local estimate for separate repairs. In the smaller links the overload
stays fixed, while the block capacity drops by one at each step. -/

open Finset

namespace BinaryCover

variable {X : Type} {U : Finset X} {K k e t b : ℕ}

theorem missing (h : Serves U k t b) (hk : t ≤ k) (hu : k < U.card) :
    t + 1 ≤ b := by
  induction t generalizing k b U with
  | zero => exact nonempty h (by omega)
  | succ t ih =>
    obtain ⟨V, c, hv, cov, he⟩ := link h (by omega)
    have hmin := ih cov (by omega) (by omega)
    have hlt : c < b := by
      by_contra! hc
      have h1 := Nat.mul_le_mul_left k hc
      have h2 := Nat.mul_lt_mul_of_pos_right hu (show 0 < c by omega)
      omega
    omega

/-- Two consecutive sums of the link inequality, with K the original capacity. -/
private theorem sums (h : Serves U k t b) (hk : t ≤ k)
    (hu : U.card = k + e) (he : 0 < e) (heK : e ≤ K) (hK : k ≤ K) :
    K + e * (t + 1).choose 2 ≤ K * b ∧
    K ^ 2 + ((t + 1).choose 3 + t) * e ^ 2 ≤ K ^ 2 * b := by
  induction t generalizing k b U with
  | zero =>
    have hb := nonempty h (by omega)
    have one := Nat.mul_le_mul_left K hb
    have two := Nat.mul_le_mul_left (K ^ 2) hb
    simpa [show Nat.choose 1 3 = 0 by decide] using And.intro one two
  | succ t ih =>
    obtain ⟨V, c, hv, cov, first⟩ := link h (by omega)
    obtain ⟨low, high⟩ := ih cov (by omega) (by omega) (by omega)
    have nc := missing cov (by omega) (by omega)
    have cb : c ≤ b := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
      exact (Nat.mul_le_mul_right _ (show k ≤ U.card by omega)).trans first
    have step : K * c + e * c ≤ K * b := by
      rw [hu] at first
      nlinarith [Nat.mul_le_mul_right (b-c) hK, Nat.sub_add_cancel cb,
        congrArg (K * ·) (Nat.sub_add_cancel cb), congrArg (k * ·) (Nat.sub_add_cancel cb)]
    constructor
    · rw [Nat.choose_succ_succ (t+1) 1, Nat.choose_one_right, Nat.mul_add, add_comm (e * _),
        ← add_assoc]
      exact (Nat.add_le_add low (Nat.mul_le_mul_left e nc)).trans step
    · rw [Nat.choose_succ_succ (t+1) 2]
      calc
        _ = (K ^ 2 + ((t+1).choose 3 + t) * e ^ 2) + (e + e * (t+1).choose 2) * e := by ring
        _ ≤ K ^ 2 * c + K * c * e := Nat.add_le_add high
          (Nat.mul_le_mul_right e ((Nat.add_le_add_right heK _).trans low))
        _ = K * (K * c + e * c) := by ring
        _ ≤ K * (K * b) := Nat.mul_le_mul_left K step
        _ = _ := by ring

def cubic (t : ℕ) := (t + 1).choose 3 + t

theorem localCharge (h : Serves U k t (1 + b)) (hk : t ≤ k)
    (hu : U.card = k + e) (he : 0 < e) (heK : e ≤ k) :
    cubic t * e ^ 2 ≤ k ^ 2 * b := by
  have hi := (sums h hk hu he heK le_rfl).2
  rw [Nat.mul_add, mul_one] at hi
  exact Nat.le_of_add_le_add_left hi

end BinaryCover
