module

public import Latin011.Autocorrelation
public import Latin011.RankBridge
public import Latin011.ShortfallData

@[expose] public section

open scoped BigOperators

namespace LatinFullKernel

open LatinShortfall

def corrAt (k q d : ℕ) : ℚ := rankInterp (fun i => (Data.corr k i : ℚ)) q d

def tableWave (k : Fin 10) (r : ZMod 96) : ℚ := Data.wave k r.val

private theorem table_autocorr (k : Fin 10) {d : ℕ} (hd : d < 49) :
    autocorr (tableWave k) (d : ZMod 96) = (Data.corr k d : ℚ) := by
  unfold tableWave
  rw [autocorr_sum_range (n := 96) (fun r => (Data.wave k r : ℚ)) d]
  exact_mod_cast (Data.correlation_checked k ⟨d, hd⟩).symm

private theorem rankGap_natAbs (a b : ℕ) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = rankGap a b := by
  unfold rankGap
  omega

private theorem replicated_table_autocorr {q : ℕ} [NeZero q] (k : Fin 10)
    {d : ℕ} (hd : d < 48 * q) :
    autocorr (replicateWave (q := q) (tableWave k)) (d : ZMod (96*q)) =
      (q : ℚ) * corrAt k q d := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hdiv : d / q < 48 := (Nat.div_lt_iff_lt_mul hq).2 hd
  have hdmod : d % q ≤ q := (Nat.mod_lt _ hq).le
  have hqrat : (q : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [autocorr_replicate, table_autocorr k (by omega), table_autocorr k (by omega),
    Nat.cast_sub hdmod]
  unfold corrAt rankInterp
  field_simp

theorem corrAt_product_nonneg {I : Type*} [Fintype I] {q : ℕ} (hq : 0 < q)
    (k l : Fin 10) (x y : I → Fin (48*q)) :
    0 ≤ ∑ i, ∑ j, corrAt k q (rankGap (x i).val (x j).val) *
      corrAt l q (rankGap (y i).val (y j).val) := by
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hgap (a b : Fin (48*q)) : rankGap a.val b.val < 48*q := by
    have ha := a.isLt
    have hb := b.isLt
    unfold rankGap
    omega
  have rewrite (c : Fin 10) (a b : Fin (48*q)) :
      autocorr (replicateWave (q := q) (tableWave c))
        ((a.val : ZMod (96*q)) - (b.val : ZMod (96*q))) =
        (q : ℚ) * corrAt c q (rankGap a.val b.val) := by
    rw [autocorr_natAbs_sub, rankGap_natAbs, replicated_table_autocorr c (hgap a b)]
  have h := autocorr_product_nonneg (replicateWave (q := q) (tableWave k))
    (replicateWave (q := q) (tableWave l))
    (fun i => ((x i).val : ZMod (96*q))) (fun i => ((y i).val : ZMod (96*q)))
  simp only [rewrite] at h
  have factor (a b : ℚ) : ((q : ℚ) * a) * ((q : ℚ) * b) = (q : ℚ)^2 * (a*b) := by ring
  simp_rw [factor, ← Finset.mul_sum] at h
  have hqrat : 0 < (q : ℚ)^2 := by positivity
  exact nonneg_of_mul_nonneg_right h hqrat

end LatinFullKernel
