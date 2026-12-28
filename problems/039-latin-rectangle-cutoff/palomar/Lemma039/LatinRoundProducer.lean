module

public import Lemma039.LatinEnergyPack
public import Lemma039.LatinActualProducer

@[expose] public section

/-! Discharge the score interface using the log-free estimate at the
    actual permutations. Only the outer, unused Boolean is supplied. -/
open LatinGrowth
namespace LatinRound

theorem producer : LatinActual.Producer ((2 : ℝ)^20) := by
  intro m p C _ _ hm hp hpowers lo hi U
  let : Fintype U.E := U.finite
  let : Nonempty U.E := U.ne
  let : DecidableEq U.E := U.decEq
  dsimp only
  intro T hT r c draw P order
  have h := LatinEnergy.without_levels U hm hp hpowers lo.le hi T hT r c
    (fun i => (draw i, false)) P order
  have en : 0 ≤ energy P := by
    unfold energy
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    split
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl
  have nonneg : 0 ≤ (m : ℝ)*p*energy P := mul_nonneg (by positivity) en
  have lev : 1 ≤ LatinDisc.levels p :=
    le_trans (by norm_num) (LatinDisc.levels_ge p)
  unfold LatinActual.Signed
  exact h.trans (le_mul_of_one_le_right (nonneg.trans h) (one_le_pow₀ lev))

end LatinRound
