module

public import Lemma039.Projection
public import Lemma039.Labels

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

def target (n : ℕ) := ((n:ℝ)+1)/(3*n)

variable {E : Type*} [DecidableEq E] {m p : ℕ}

def mismatch (τ : E → E) (z : E → H m) (a c : E) :=
  delta (z a) (z c) + delta (z a) (-z c) - delta a c - delta a (τ c)

theorem match_zero {τ : E → E} {z : E → H m} (hz : Function.Injective z)
    (he : ∀ a, z (τ a) = -z a) (a c : E) : mismatch τ z a c = 0 := by
  simp only [mismatch,← he,delta,hz.eq_iff]
  ring

variable [Fintype E] [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)}

omit [DecidableEq E] in
/-- Literal center of the normalized position distances with the actual label count. -/
theorem exact_target (hT : Transversal T) (a : E) :
    target (symbols E T).card = 1/3 + 2/(3*(Fintype.card E:ℝ)*width p) := by
  have hc : (Fintype.card E : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨a⟩).ne'
  have ht : (T.card:ℝ) ≠ 0 := by exact_mod_cast hT.positive.ne'
  rw [target,symbol_count,Nat.cast_mul,← hT.real_card]
  field_simp

/-- General form of (10) with the defect in (13). The formula itself does
    not need injectivity, equivariance, or even the involution law. -/
theorem cancellation_with_defect (hT : Transversal T) (τ : E → E) (z : E → H m) (a c : E) :
    1/3 + rowMean m (fun b => K b (z a) (z c)) / width p -
        2*projection τ a c/(3*width p) =
      target (symbols E T).card + mismatch τ z a c / (3*width p) := by
  rw [K_mean, projection, exact_target hT a, mismatch]
  ring

theorem cancellation_injective (hT : Transversal T) (τ : E → E) (z : E → H m)
    (hz : Function.Injective z) (he : ∀ a, z (τ a) = -z a) (a c : E) :
    1/3 + rowMean m (fun b => K b (z a) (z c)) / width p -
        2*projection τ a c/(3*width p) = target (symbols E T).card := by
  rw [cancellation_with_defect hT, match_zero hz he, zero_div, add_zero]

theorem full_cancellation (hT : Transversal T) (a c : H m) :
    1/3 + rowMean m (fun b => K b a c) / width p -
        2*projection Neg.neg a c/(3*width p) = target (symbols (H m) T).card :=
  cancellation_injective hT Neg.neg id Function.injective_id (fun _ => rfl) a c

theorem full_self_opposite (hT : Transversal T) (a : H m) (ha : a = -a) :
    1/3 + ((2:ℝ)/3) / width p -
        2*(1-1/(m:ℝ)^2)/(3*width p) = target (symbols (H m) T).card := by
  have h := full_cancellation hT a a
  rw [self_opposite_mean a ha,projection,← ha,delta_self,card_H,Nat.cast_pow] at h
  norm_num at h ⊢
  exact h

/-- Even after subtracting the leading correction, the raw line bias
    usually leaves a nonzero term. This statement is about the raw scores. -/
theorem finite_full_remainder (hp : 5 ≤ p) (hT : Transversal T) (h : p.Coprime m)
    {u v : H m × ZMod p} (hu : u ∈ symbols (H m) T) (hv : v ∈ symbols (H m) T)
    (hne : u ≠ v) :
    1/3 + (basicMean T u v - rawSquare p u.1 v.1) -
        2*projection Neg.neg u.1 v.1/(3*width p) =
      target (symbols (H m) T).card + indicator u.1 v.1 / (p*width p) := by
  have hn := (width_pos (Fact.out : p.Prime).one_lt).ne'
  have h0 : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have he : (p+1:ℝ)/(p*width p)*indicator u.1 v.1 =
      indicator u.1 v.1/width p + indicator u.1 v.1/(p*width p) := by
    field_simp
  rw [distinct_scores hp hT h hu hv hne, he, ← full_cancellation hT u.1 v.1, K_mean, indicator]
  ring

end LatinPhase
end
