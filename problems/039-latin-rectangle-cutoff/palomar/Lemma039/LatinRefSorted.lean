module

public import Lemma039.LatinRefCount
public import Lemma039.LatinRefRank
public import Lemma039.LatinRank

@[expose] public section

/-! From an arbitrary tie order to proximity to the physical key.
    This uses the existing midpoint estimate for the chosen row profile. -/
open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinRef

variable {E : Type*} [Fintype E] {m p n : ℕ} [NeZero m] [Fact p.Prime]
  {T : Finset (ZMod p)} {j : ZMod p} {τ : E → E}
  {z : E → H m} {F g : E → ℝ → ℝ}

theorem observed_tie (hT : Transversal T) (hj : j ∈ T)
    (h : Compatible τ z g) (b : H m) (Q : ∀ a, Quantile (F a) (g a))
    (u : E × ZMod p) :
    (tieCount (symbols E T) (rowKey z g (b,j)) u:ℝ) ≤ Fintype.card E := by
  let v := rowKey z g (b,j) u
  have hh := h.half_pool hT hj b (fun y => if y = v then (1:ℝ) else 0)
  have e : (∑ a, ∑ s ∈ LatinPhase.star p, if key z g b a s = v then (1:ℝ) else 0)
      ≤ ∑ _ : E, (2:ℝ) := sum_le_sum fun a _ => key_mass p (Q a) (theta b (z a)) v
  rw [sum_const,card_univ,nsmul_eq_mul, ← hh] at e
  rw [tieCount,natCast_card_filter]
  unfold v at e
  linarith only [e]

variable [Nonempty E]

theorem observed_rank (hT : Transversal T) (hj : j ∈ T)
    (h : Compatible τ z g) (b : H m) (Q : Balanced F g)
    (c : Fin n ≃ ↥(symbols E T)) (P : Equiv.Perm (Fin n))
    (sorted : ∀ x y, rowKey z g (b,j) (c x).val < rowKey z g (b,j) (c y).val → P x < P y)
    (x : Fin n) :
    |((P x).val:ℝ) + 1/2 - (n:ℝ) * rowKey z g (b,j) (c x).val| ≤
      3*(Fintype.card E:ℝ) := by
  let a := (c x).val.1
  let u := (c x).val.2
  let M := mid z g b a (j*u)
  let K := rowKey z g (b,j) (c x).val
  let prior := priorCount (symbols E T) (rowKey z g (b,j)) (c x).val
  let tied := tieCount (symbols E T) (rowKey z g (b,j)) (c x).val
  obtain ⟨hn,size⟩ := board_size hT c
  have eq : (n:ℝ)*M = (prior:ℝ) + (tied:ℝ)/2 := by
    unfold M
    rw [← h.row_mid hT hj,rowMid,credit_count,← enum_card c,mul_div_cancel₀ _ hn.ne']
  obtain ⟨l,r⟩ := rank_bounds _ _ c P sorted x
  have hl : (prior:ℝ) ≤ (P x).val := by exact_mod_cast l
  have hu : ((P x).val:ℝ) + 1 ≤ (prior:ℝ) + tied := by exact_mod_cast (Nat.succ_le_of_lt r)
  have cap : (tied:ℝ) ≤ Fintype.card E := observed_tie hT hj h b Q.quantile _
  have near : |((P x).val:ℝ) + 1/2 - (n:ℝ)*M| ≤ (Fintype.card E:ℝ)/2 := by
    rw [eq,abs_le]
    constructor <;> linarith only [hl,hu,cap]
  have step : |(n:ℝ)*M - n*K| ≤ 5*(Fintype.card E:ℝ)/2 := by
    rw [← mul_sub,abs_mul,abs_of_pos hn]
    have close : |M - K| ≤ 5/width p := mid_key Q z b a (j*u)
    refine (mul_le_mul_of_nonneg_left close hn.le).trans_eq ?_
    rw [← mul_div_assoc, div_eq_div_iff (wide p).ne' (by norm_num : (2:ℝ) ≠ 0)]
    linarith only [size]
  refine (abs_sub_le _ ((n:ℝ)*M) _).trans ?_
  exact (add_le_add near step).trans_eq (by ring)

end LatinRef
end
