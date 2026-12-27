module

public import Lemma036.Sorted
public import Lemma036.IdealDistance
public import Lemma036.Resample

@[expose] public section

open Finset
namespace LatinGrid
variable {m n : ℕ} [NeZero m]

def cutset (x z : Fin n) (p : Route m) (j : ZMod m) :=
  initial m (tier p j + tie x z)

theorem cut_valid (x z : Fin n) (p : Route m) (j : ZMod m) :
    tier p j + tie x z ≤ m := by
  have h := tier_lt p j
  unfold tie
  split <;> omega

def cutValue (x : Fin n) (p : Route m) (c : ZMod m → ℚ) (z : Fin n) :=
  unitScore (cutset x z p) c

theorem single_eq (x : Fin n) (p : Route m) (c : ZMod m → ℚ) (z : Fin n) (q : Route m) :
    cutValue x p c z q =
      ∑ j, c j * (if tier q j < tier p j + tie x z then (1:ℚ) else 0) := by
  unfold cutValue unitScore score
  apply sum_congr rfl
  intro j _
  have eq : atRow j (q.1,(q.2:ZMod m)) ∈ cutset x z p j ↔ tier q j < tier p j + tie x z :=
    mem_filter.trans (and_iff_right (mem_univ _))
  split_ifs with h h' h'
  · rfl
  · exact False.elim (h' (eq.mp h))
  · exact False.elim (h (eq.mpr h'))
  · rfl

theorem single_var (x : Fin n) (p : Route m) {c : ZMod m → ℚ} (z : Fin n)
    (hc : ∀ j, |c j| ≤ 1) (hm : sigma m ≤ 4) :
    variance (cutValue x p c z) ≤ 32 * m := by
  have hb : ∀ j, TwoBands (cutset x z p j) :=
    fun j => initial_bands _ (cut_valid x z p j)
  refine (unit_variance _ c hb hm).trans (mul_le_mul_of_nonneg_left ?_ (by decide))
  calc
    _ ≤ ∑ _j : ZMod m, (1:ℚ) := by
      apply sum_le_sum
      intro j _
      have h := abs_le.mp (hc j)
      nlinarith [h.1,h.2]
    _ = _ := by simp [ZMod.card]

theorem single_change (x : Fin n) (p : Route m) {c : ZMod m → ℚ} (z : Fin n)
    (hc : ∀ j, |c j| ≤ 1) (q s : Route m) :
    |cutValue x p c z q - cutValue x p c z s| ≤ m := by
  rw [single_eq,single_eq,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : ZMod m, (1:ℚ) := by
      apply sum_le_sum
      intro j _
      split_ifs <;> simp [hc]
    _ = _ := by simp [ZMod.card]

def ref (p : Route m) (c : ZMod m → ℚ) := ∑ j, c j * ((tier p j:ℚ)/m)

theorem single_mean (x : Fin n) (p : Route m) {c : ZMod m → ℚ} (z : Fin n)
    (hc : ∀ j, |c j| ≤ 1) :
    |avg (cutValue x p c z) - ref p c| ≤ 1 := by
  have e : avg (cutValue x p c z) = baseline (cutset x z p) c :=
    mean_score _ c (fun a : (ZMod m)ˣ => (a:ZMod m))
  rw [e,baseline,ref,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hp := NeZero.pos m
  calc
    _ ≤ ∑ _j : ZMod m, (1:ℚ)/m := by
      apply sum_le_sum
      intro j _
      rw [cutset,initial_card _ (cut_valid x z p j),Nat.cast_add,← mul_sub,← sub_div,
          add_sub_cancel_left,abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) (tie x z)),
          abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) m)]
      have hz : (tie x z : ℚ) ≤ 1 := by unfold tie; split <;> norm_num
      exact (mul_le_mul (hc j) (div_le_div_of_nonneg_right hz (by positivity))
        (by positivity) (by decide)).trans_eq (one_mul _)
    _ = _ := by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]; field_simp

end LatinGrid
