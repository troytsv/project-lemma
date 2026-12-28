module

public import Lemma039.Restriction
public import Lemma039.Keys

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

variable {E : Type*} [DecidableEq E] {m : ℕ}

/-- An ordered collision of two different classes under the phase map. -/
def collision (z : E → H m) (a c : E) := delta (z a) (z c) - delta a c

theorem collision_bit (z : E → H m) (a c : E) :
    collision z a c = if a ≠ c ∧ z a = z c then 1 else 0 := by
  by_cases h : a = c
  · subst c; simp [collision,delta]
  · simp [collision,delta,h]

theorem collision_split {τ : E → E} {z : E → H m} (he : ∀ a, z (τ a) = -z a) (a c : E) :
    mismatch τ z a c = collision z a c + collision z a (τ c) := by
  rw [mismatch,collision,collision,he]
  ring

theorem defect_three {τ : E → E} {z : E → H m} (he : ∀ a, z (τ a) = -z a) (a c : E) :
    mismatch τ z a c = 0 ∨ mismatch τ z a c = 1 ∨ mismatch τ z a c = 2 := by
  rw [collision_split he,collision_bit,collision_bit]
  split <;> split <;> norm_num

theorem defect_total [Fintype E] {τ : E → E} (hτ : Function.Involutive τ)
    {z : E → H m} (he : ∀ a, z (τ a) = -z a) :
    ∑ a, ∑ c, mismatch τ z a c = 2 * ∑ a, ∑ c, collision z a c := by
  simp only [collision_split he, sum_add_distrib, sum_involution hτ (collision z _), two_mul]

abbrev Copies (S : Finset (H m)) := H m ⊕ ↥S

variable {S : Finset (H m)}

def forgetCopy (S : Finset (H m)) : Copies S → H m := Sum.elim id Subtype.val

def copyNeg (hs : Stable Neg.neg S) : Copies S → Copies S :=
  Sum.map Neg.neg (within hs)

theorem copy_involution (hs : Stable Neg.neg S) : Function.Involutive (copyNeg hs) := by
  rintro (a|a)
  · exact congrArg Sum.inl (neg_neg a)
  · exact congrArg Sum.inr (within_involution hs a)

theorem copy_phase (hs : Stable Neg.neg S) (a : Copies S) :
    forgetCopy S (copyNeg hs a) = -forgetCopy S a := by
  cases a <;> rfl

theorem def_inl (hs : Stable Neg.neg S) (a c : H m) :
    mismatch (copyNeg hs) (forgetCopy S) (Sum.inl a) (Sum.inl c) = 0 := by
  rw [collision_split (copy_phase hs),collision_bit,collision_bit]
  simp [copyNeg,forgetCopy]

theorem def_inr (hs : Stable Neg.neg S) (a c : ↥S) :
    mismatch (copyNeg hs) (forgetCopy S) (Sum.inr a) (Sum.inr c) = 0 := by
  rw [collision_split (copy_phase hs),collision_bit,collision_bit]
  change (if Sum.inr (α := H m) a ≠ Sum.inr c ∧ a.val = c.val then (1:ℝ) else 0) +
      (if Sum.inr (α := H m) a ≠ Sum.inr (within hs c) ∧
        a.val = (within hs c).val then 1 else 0) = 0
  simp [Subtype.val_injective.eq_iff]

variable [NeZero m]

theorem card_copies (S : Finset (H m)) :
    Fintype.card (Copies S) = m^2 + S.card := by
  rw [Fintype.card_sum,card_H,Fintype.card_coe]

theorem collision_total (S : Finset (H m)) :
    ∑ a : Copies S, ∑ c, collision (forgetCopy S) a c = 2 * (S.card:ℝ) := by
  have dsum (a : H m) : ∑ b : H m, delta a b = 1 := by
    simpa only [mul_one] using delta_sum a (fun _ => 1)
  have esum (a : H m) : ∑ b : H m, delta b a = 1 := by
    simpa only [delta_comm a] using dsum a
  have rr (a c : ↥S) : collision (forgetCopy S) (.inr a) (.inr c) = 0 := by
    simp [collision, forgetCopy, delta, Subtype.val_injective.eq_iff]
  have ll (a c : H m) : collision (forgetCopy S) (.inl a) (.inl c) = 0 := by
    simp [collision, forgetCopy, delta]
    split <;> simp_all only [ite_true,ite_false,sub_self]
  have lr (a : H m) (c : ↥S) : collision (forgetCopy S) (.inl a) (.inr c) = delta a c.val := by
    simp [collision, forgetCopy, delta]
    split <;> simp_all only [ite_true,ite_false]
  have rl (a : ↥S) (c : H m) : collision (forgetCopy S) (.inr a) (.inl c) = delta a.val c := by
    simp [collision, forgetCopy, delta]
    split <;> simp_all only [ite_true,ite_false]
  simp only [Fintype.sum_sum_type, rr, ll, lr, rl, sum_const_zero, add_zero, zero_add,dsum]
  rw [sum_comm]
  simp only [esum,sum_const, card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one,two_mul]

theorem copy_defect_total (hs : Stable Neg.neg S) :
    ∑ a : Copies S, ∑ c, mismatch (copyNeg hs) (forgetCopy S) a c = 4*(S.card:ℝ) := by
  rw [defect_total (copy_involution hs) (copy_phase hs),collision_total]
  ring

theorem copy_cancellation {p : ℕ} [Fact p.Prime] {T : Finset (ZMod p)}
    (hT : Transversal T) (hs : Stable Neg.neg S) (a c : Copies S) :
    1/3 + rowMean m (fun b => K b (forgetCopy S a) (forgetCopy S c)) / width p -
        2*projection (copyNeg hs) a c/(3*width p) =
      target (symbols (Copies S) T).card +
        mismatch (copyNeg hs) (forgetCopy S) a c / (3*width p) :=
  cancellation_with_defect hT (copyNeg hs) (forgetCopy S) a c

end LatinPhase
end
