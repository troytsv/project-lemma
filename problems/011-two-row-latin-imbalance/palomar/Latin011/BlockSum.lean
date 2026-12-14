module

public import Latin011.BlockEnvelope

@[expose] public section

open scoped BigOperators
open Finset
namespace LatinBlocks

def indexDiff (i j : Fin 9) : ℤ := (i.val:ℤ)-j.val
def totalCost (p : Fin 9 → Fin 9) (s : ℤ) :=
  ∑ i, ∑ j, cost (indexDiff i j) (indexDiff (p i) (p j)) s
def totalKernel (p : Fin 9 → Fin 9) (q d : ℚ) :=
  ∑ i, ∑ j, kernel (indexDiff i j) (indexDiff (p i) (p j)) q d

private theorem positive_bound (p : Fin 9 → Fin 9) (q d : ℚ) (hd : 0 ≤ d) (hq : d ≤ q)
    (h0 : totalCost p 0 = 174) (h1 : totalCost p 1 = 164) :
    totalKernel p q d ≤ 174*q-10*d := by
  have es := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ =>
    envelope (indexDiff i j) (indexDiff (p i) (p j)) q d hd hq))
  unfold totalKernel
  apply es.trans
  simp_rw [sum_add_distrib, ← sum_mul]
  have a : (∑ i, ∑ j, (cost (indexDiff i j) (indexDiff (p i) (p j)) 0 : ℚ)) = 174 := by
    exact_mod_cast h0
  have b : (∑ i, ∑ j, (cost (indexDiff i j) (indexDiff (p i) (p j)) 1 : ℚ)) = 164 := by
    exact_mod_cast h1
  rw [a,b]; linarith

theorem block_bound (p : Fin 9 → Fin 9) (q d : ℚ) (hd : |d| ≤ q)
    (h0 : totalCost p 0 = 174) (h1 : totalCost p 1 = 164) :
    totalKernel p q d ≤ 174*q-10*|d| := by
  rcases le_or_gt 0 d with h | h
  · rw [abs_of_nonneg h] at *
    exact positive_bound p q d h hd h0 h1
  · have e : totalKernel p q d = totalKernel p q (-d) := by
      unfold totalKernel
      rw [sum_comm (f := fun i j => kernel (indexDiff i j) (indexDiff (p i) (p j)) q d)]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      rw [kernel_reflect]
      simp [indexDiff, neg_sub]
    rw [abs_of_nonpos h.le] at *
    rw [e]
    exact positive_bound p q _ (by linarith) hd h0 h1

theorem all_offsets (p : Fin 9 → Fin 9) (q : ℕ)
    (h0 : totalCost p 0 = 174) (h1 : totalCost p 1 = 164) :
    3*(∑ x : Fin q, ∑ y : Fin q, totalKernel p q ((x.val:ℚ)-y.val)) ≤
      512*(q:ℚ)^3 + 10*q := by
  have dif (x y : Fin q) : |(x.val:ℚ)-y.val| ≤ q := by
    have hx : (x.val:ℚ) ≤ q := by exact_mod_cast x.isLt.le
    have hy : (y.val:ℚ) ≤ q := by exact_mod_cast y.isLt.le
    have hx0 : (0:ℚ) ≤ x.val := by positivity
    have hy0 : (0:ℚ) ≤ y.val := by positivity
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have bound := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ) (fun y _ =>
    block_bound p q _ (dif x y) h0 h1))
  have dist := LatinTail.tail_total (Equiv.refl (Fin q)) 0
  simp [LatinTail.rankDist] at dist
  simp_rw [sum_sub_distrib, ← mul_sum] at bound
  simp at bound
  linarith

end LatinBlocks
