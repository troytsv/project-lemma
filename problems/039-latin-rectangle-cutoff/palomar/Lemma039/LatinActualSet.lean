module

public import Lemma039.LatinQuickActual
public import Lemma039.LatinGrowthColumns
public import Lemma039.LatinGrowthMoment

@[expose] public section

namespace LatinActual

/-- One deletion pays both the prefix price and the signed energy budget.
The empty deletion is allowed, with no positive lower bound on either cost. -/
theorem select {k N n p : ℕ} (P : LatinGrid.Layout k N) (h : n ≤ N)
    (s : 2*(N-n) ≤ N) (e : 16*k*(N+1) ≤ 2^LatinGrowth.indexBound p) :
    ∃ D : Finset (Fin N), D.card = N-n ∧ Nonempty (LatinShort.Enum D n) ∧
      LatinShort.Prefix P D (LatinGrowth.prefixPrice p (N-n):ℝ) ∧
      (N:ℝ)*LatinShort.loss P D ≤ 20*D.card*LatinShort.energy P ∧
      (N:ℝ)*LatinQuick.pairLoss P D ≤ 20*D.card*LatinGrowth.energy P := by
  have hd : N-n ≤ LatinGrowth.varianceScale (N-n) ^ 2 := by
    by_cases hz : N-n = 0
    · exact hz.le.trans (Nat.zero_le _)
    · exact (LatinGrowth.variance_size (Nat.pos_of_ne_zero hz)).1
  obtain ⟨D,hD,pref,paid⟩ := LatinQuick.common P s hd e
  refine ⟨D,hD,LatinQuick.names (by omega),?_,paid,?_⟩
  · rw [LatinGrowth.prefixPrice, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    exact pref
  · have pair : LatinQuick.pairEnergy P = LatinGrowth.energy P := rfl
    rw [← pair]
    exact (LatinQuick.loss_equiv P D D.card).mp paid

end LatinActual
