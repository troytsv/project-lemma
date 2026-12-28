module

public import Lemma039.LatinDiscLevel

@[expose] public section

open Finset
noncomputable section
namespace LatinDisc
variable {p : ℕ} [Fact p.Prime]

def suffix (k : ℕ) (s : ZMod p) : ℝ := if k ≤ s.val then 1 else 0

theorem suffix_cost (k : ℕ) :
    rMass (p := p) (fun s _ => suffix k s) ≤ flagCost p := by
  have hm (s : ZMod p) : |suffix k s| ≤ 1 := by unfold suffix; split <;> norm_num
  apply (rm_left (suffix k) hm (suffix_tv k)).trans
  unfold flagCost
  linarith only [levels_ge p]

theorem cut_sum (F : ZMod p → ℝ) (s : ZMod p) :
    (∑ j : ZMod p, suffix (j.val+1) s * (F (j+1) - F j)) = F s - F 0 := by
  have ht (n : ℕ) : (∑ i ∈ range n, (F ((i:ZMod p)+1) - F (i:ZMod p))) =
      F (n:ZMod p) - F 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring
  simp only [suffix, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  trans ∑ i ∈ range s.val, (F ((i:ZMod p)+1) - F (i:ZMod p))
  · apply sum_bij' (fun (j : ZMod p) _ => j.val) (fun (i : ℕ) _ => (i:ZMod p))
    · intro j hj
      exact mem_range.mpr (mem_filter.mp hj).2
    · intro i hi
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans (ZMod.val_lt s))]
      exact mem_range.mp hi
    · intro j _
      exact ZMod.natCast_zmod_val j
    · intro i hi
      exact ZMod.val_natCast_of_lt ((mem_range.mp hi).trans (ZMod.val_lt s))
    · intro j _
      rw [ZMod.natCast_zmod_val]
  · rw [ht, ZMod.natCast_zmod_val]

def shifted (x y : ℝ) (c : ZMod p → ℝ) (s t : ZMod p) :=
  |gap x y s t+c s| - |gap x y s t|

theorem slice_cost (hp : 5 ≤ p) (x y : ℝ) (c : ZMod p → ℝ) :
    rMass (shifted x y c) ≤
      (|c 0| + flagCost p * vTotal c) * slopeCost p := by
  let T (j s t : ZMod p) := suffix (j.val+1) s * inc x y (c j) (c (j+1)) s t
  have eq : shifted x y c = fun s t => inc x y 0 (c 0) s t + ∑ j, T j s t := by
    funext s t
    have h := cut_sum (fun j => |gap x y s t + c j|) s
    dsimp only [shifted, T, inc] at *
    rw [h, add_zero]
    ring
  have h0 := inc_cost hp x y 0 (c 0)
  rw [sub_zero] at h0
  have h1 (j : ZMod p) : rMass (T j) ≤
      flagCost p * (|c (j+1)-c j| * slopeCost p) :=
    rm_mul _ _ (suffix_cost (j.val+1)) (inc_cost hp x y (c j) (c (j+1)))
  rw [eq]
  refine ((rm_add _ _).trans (add_le_add h0
    ((rm_sum univ T).trans (sum_le_sum (fun i _ => h1 i))))).trans_eq ?_
  rw [← mul_sum, ← sum_mul, vTotal]
  ring

end LatinDisc
