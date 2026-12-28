module

public import Lemma039.Exceptional

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E] {m p : ℕ}
  [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)} {x : ZMod p}
  {μ : Law I} {z : E → H m} {g : I → E → ℝ → ℝ} {τ : E → E}
  {ρ u v : ℝ}

-- Only the displayed finite hypotheses are consumed below. In particular,
-- the estimates for the chosen law and deformation functions are *inputs*.
structure Estimates (p : ℕ) [Fact p.Prime] (τ : E → E) (z : E → H m) (μ : Law I)
    (g : I → E → ℝ → ℝ) (ρ u v : ℝ) : Prop where
  radius : 0 ≤ ρ
  cal_nonneg : 0 ≤ u
  var_nonneg : 0 ≤ v
  compatible : ∀ i, Compatible τ z (g i)
  close : CloseRanks p z g ρ
  calibrated : ∀ a c, |calibrationError τ a c (mixture (p := p) μ z g a c)| ≤ u
  changed : ∀ a c, ∑ r ∈ regular p, |variation (mixture μ z g a c) (z a) (z c) r| ≤
    (regular p).card * v

def pairDeviation (μ : Law I) (z : E → H m) (g : I → E → ℝ → ℝ)
    (T : Finset (ZMod p)) (a c : E × ZMod p) : ℝ :=
  if a = c then 0 else |observation μ z g T a c - target (symbols E T).card|

def ordinaryCost (p : ℕ) (u v : ℝ) := u + 2*v + 1/(width p)^2
def sameCost (p n : ℕ) (ρ : ℝ) := 2*ρ + 2/width p + 1/(3*(n:ℝ))
def allowance (p n : ℕ) (ρ u v : ℝ) := ordinaryCost p u v + 2/width p * sameCost p n ρ

theorem law_has_point (μ : Law I) : Nonempty I := by
  by_contra h
  have he : (univ : Finset I) = ∅ := by
    ext i
    exact (h ⟨i⟩).elim
  have := μ.sum_one
  rw [he, sum_empty] at this
  exact zero_ne_one this

theorem Estimates.phase (h : Estimates p τ z μ g ρ u v) (a : E) : z (τ a) = -z a := by
  obtain ⟨i⟩ := law_has_point μ
  exact (h.compatible i).phase a

theorem Estimates.regular_bill (h : Estimates p τ z μ g ρ u v)
    (hp : 5 ≤ p) (hT : Transversal T) (hx : x ∈ T) (a c : E) :
    ∑ y ∈ T.erase x, pairDeviation μ z g T (a,x) (c,y) ≤
      T.card * (ordinaryCost p u v + mismatch τ z a c/(3*width p)) := by
  let R := target (symbols E T).card
  let δ := mismatch τ z a c/(3*width p)
  let f := fun y => observation μ z g T (a,x) (c,y)
  have hw := width_pos (Fact.out : p.Prime).one_lt
  have hδ : 0 ≤ δ := by
    apply div_nonneg _ (by positivity)
    rcases defect_three h.phase a c with ht|ht|ht <;> rw [ht] <;> norm_num
  have hs : ∑ y ∈ T.erase x, |f y - (R+δ)| ≤
      (T.erase x).card * ordinaryCost p u v := by
    refine (observation_sum μ hp hT hx h.compatible a c (h.changed a c)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add_left (h.calibrated a c) _) _) (Nat.cast_nonneg _)
  have hstep (y : ZMod p) (hy : y ∈ T.erase x) :
      pairDeviation μ z g T (a,x) (c,y) ≤ |f y - (R+δ)| + δ := by
    have hn : (a,x) ≠ (c,y) := fun hh => (mem_erase.mp hy).1 (congrArg Prod.snd hh.symm)
    rw [pairDeviation,ite_eq_right hn]
    have h' := abs_sub_le (f y) (R+δ) R
    rw [add_sub_cancel_left,abs_of_nonneg hδ] at h'
    exact h'
  refine (sum_le_sum hstep).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  refine (add_le_add_left hs _).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (erase_subset x T))
  have hu := h.cal_nonneg
  have hv := h.var_nonneg
  change 0 ≤ ordinaryCost p u v + δ
  unfold ordinaryCost
  positivity

theorem Estimates.same_bill (h : Estimates p τ z μ g ρ u v)
    (hp : 5 ≤ p) (hT : Transversal T) (hx : x ∈ T) (a c : E) :
    pairDeviation μ z g T (a,x) (c,x) ≤
      sameCost p (symbols E T).card ρ + collision z a c/3 := by
  by_cases hac : a = c
  · subst c
    rw [pairDeviation,ite_eq_left rfl,collision,delta_self,delta_self,sub_self,zero_div,add_zero]
    have hw := width_pos (Fact.out : p.Prime).one_lt
    have hρ := h.radius
    unfold sameCost
    positivity
  · rw [pairDeviation,ite_eq_right (fun h => hac (congrArg Prod.fst h))]
    exact exceptional_bound μ hp hT hx h.compatible h.close hac

theorem Estimates.pair_bill (h : Estimates p τ z μ g ρ u v)
    (hp : 5 ≤ p) (hT : Transversal T) (a c : E) :
    ∑ x ∈ T, ∑ y ∈ T, pairDeviation μ z g T (a,x) (c,y) ≤
      (T.card:ℝ)^2 * allowance p (symbols E T).card ρ u v +
        (T.card:ℝ)^2 * (mismatch τ z a c / (3*width p)) +
        T.card * (collision z a c/3) := by
  have hw := width_pos (Fact.out : p.Prime).one_lt
  have hmain (x) (hx : x ∈ T) :
      ∑ y ∈ T, pairDeviation μ z g T (a,x) (c,y) ≤
        T.card*(ordinaryCost p u v + mismatch τ z a c/(3*width p)) +
        (sameCost p (symbols E T).card ρ + collision z a c/3) := by
    rw [← sum_erase_add _ _ hx]
    exact add_le_add (h.regular_bill hp hT hx a c) (h.same_bill hp hT hx a c)
  refine (sum_le_sum hmain).trans ?_
  rw [sum_const,nsmul_eq_mul,allowance]
  have ht : (T.card:ℝ) * (2 / width p) = 1 := by
    rw [← mul_div_assoc,mul_comm (T.card:ℝ),hT.real_card,div_self hw.ne']
  have ht' := congrArg (fun r : ℝ => T.card * r * sameCost p (symbols E T).card ρ) ht
  exact le_of_eq (by linarith only [ht'])

end LatinPhase
end
