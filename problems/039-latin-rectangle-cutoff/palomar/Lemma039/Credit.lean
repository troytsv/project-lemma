module

public import Lemma039.Keys

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

variable {U : Type*}

def priorCount (A : Finset U) (f : U → ℝ) (i : U) :=
  (A.filter (fun j => f j < f i)).card
def tieCount (A : Finset U) (f : U → ℝ) (i : U) :=
  (A.filter (fun j => f j = f i)).card

theorem credit_count (A : Finset U) (f : U → ℝ) (i : U) :
    (∑ j ∈ A, credit (f j) (f i)) =
      (priorCount A f i:ℝ) + (tieCount A f i:ℝ)/2 := by
  rw [priorCount,tieCount,natCast_card_filter,natCast_card_filter,div_eq_mul_inv,
    sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : f j < f i
  · simp [credit,h,h.ne]
  · by_cases e : f j = f i
    · simp [credit,e]
    · simp [credit,h,e]

theorem range_center (k : ℕ) : (∑ i ∈ range k, ((i:ℝ)+1/2)) = (k:ℝ)^2/2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

/-- Uniformly choosing one of the consecutive integer positions in a tie
    block gives precisely the half-credit rank, including the label itself. -/
theorem credit_uniform (A : Finset U) (f : U → ℝ) (i : U) (hi : i ∈ A) :
    (∑ j ∈ A, credit (f j) (f i)) / A.card =
      (∑ r ∈ range (tieCount A f i),
        (((priorCount A f i + r : ℕ):ℝ) + 1/2) / A.card) / tieCount A f i := by
  have ht : 0 < (tieCount A f i:ℝ) := by
    exact_mod_cast (show 0 < tieCount A f i from card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩)
  have hn : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨i,hi⟩
  rw [credit_count]
  simp only [Nat.cast_add, add_assoc, div_eq_mul_inv, ← sum_mul]
  have h := range_center (tieCount A f i)
  simp only [div_eq_mul_inv] at h
  rw [sum_add_distrib, sum_const,card_range,nsmul_eq_mul,h]
  field_simp

variable {E : Type*} [Fintype E] {m p : ℕ}

theorem literal_mid (T : Finset (ZMod p)) (z : E → H m) (g : E → ℝ → ℝ)
    (q : H m × ZMod p) (u : E × ZMod p) (hu : u ∈ symbols E T) :
    rowMid T z g q u =
      (∑ r ∈ range (tieCount (symbols E T) (rowKey z g q) u),
        (((priorCount (symbols E T) (rowKey z g q) u + r : ℕ):ℝ) + 1/2) /
          (symbols E T).card) / tieCount (symbols E T) (rowKey z g q) u :=
  credit_uniform (symbols E T) (rowKey z g q) u hu

end LatinPhase
end
