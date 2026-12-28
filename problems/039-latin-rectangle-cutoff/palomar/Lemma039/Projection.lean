module

public import Lemma039.Bias

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

variable {E : Type*} [DecidableEq E]

theorem delta_self (a : E) : delta a a = 1 := by simp [delta]

theorem delta_comm (a c : E) : delta a c = delta c a := by
  simp only [delta, eq_comm]

theorem delta_flip {τ : E → E} (hτ : Function.Involutive τ) (a c : E) :
    delta a (τ c) = delta (τ a) c := by
  have he : a = τ c ↔ τ a = c := by
    constructor
    · rintro rfl
      exact hτ _
    · rintro rfl
      exact (hτ _).symm
  simp only [delta,he]

theorem delta_sum [Fintype E] (a : E) (f : E → ℝ) :
    ∑ c, delta a c * f c = f a := by
  simp [delta, ite_mul]

variable [Fintype E]

def projection (τ : E → E) (a c : E) :=
  (delta a c + delta a (τ c))/2 - 1/(Fintype.card E : ℝ)

variable {τ : E → E}

theorem projection_symmetric (hτ : Function.Involutive τ) (a c : E) :
    projection τ a c = projection τ c a := by
  rw [projection,projection,delta_flip hτ,delta_comm a c, delta_comm (τ a) c]

theorem projection_even (hτ : Function.Involutive τ) (a c : E) :
    projection τ a (τ c) = projection τ a c := by
  rw [projection,projection,hτ c,add_comm (delta a (τ c))]

theorem projection_apply (hτ : Function.Involutive τ) (f : E → ℝ) (a : E) :
    ∑ c, projection τ a c * f c =
      (f a + f (τ a))/2 - (∑ c, f c)/(Fintype.card E:ℝ) := by
  have e (c : E) : projection τ a c * f c =
      (delta a c * f c + delta (τ a) c * f c)/2 - f c/(Fintype.card E:ℝ) := by
    rw [projection,delta_flip hτ]
    ring
  simp only [e, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, sum_add_distrib, delta_sum]

theorem projection_sum (hτ : Function.Involutive τ) (a : E) :
    ∑ c, projection τ a c = 0 := by
  have hc : (Fintype.card E : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨a⟩).ne'
  have h := projection_apply hτ (fun _ => 1) a
  simpa only [mul_one,sum_const,card_univ,nsmul_eq_mul,div_self hc,
    one_add_one_eq_two, div_self (by norm_num : (2:ℝ) ≠ 0), sub_self] using h

theorem projection_fixed (hτ : Function.Involutive τ) (f : E → ℝ)
    (he : ∀ a, f (τ a) = f a) (hz : ∑ a, f a = 0) (a : E) :
    ∑ c, projection τ a c * f c = f a := by
  rw [projection_apply hτ, he a, hz, zero_div]
  ring

theorem projection_gram (hτ : Function.Involutive τ) (a c : E) :
    ∑ i, projection τ a i * projection τ c i = projection τ a c :=
  (projection_fixed hτ (projection τ c) (projection_even hτ c) (projection_sum hτ c) a).trans
    (projection_symmetric hτ c a)

end LatinPhase
end
