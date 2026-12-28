module

public import Lemma039.Quadratic
public import Lemma039.Totient

@[expose] public section

open Finset
namespace LatinGrid
variable {m : ℕ} [NeZero m]


def avg {α : Type} [Fintype α] (f : α → ℚ) := (∑ p, f p) / Fintype.card α

def variance {α : Type} [Fintype α] (f : α → ℚ) := avg fun p => (f p - avg f)^2

variable (S : ZMod m → Finset (ZMod m)) (c : ZMod m → ℚ)

def score (p : ZMod m × ZMod m) : ℚ :=
  ∑ j, c j * (if atRow j p ∈ S j then 1 else 0)

def baseline := ∑ j, c j * ((#(S j) : ℚ) / m)

theorem center_score (p : ZMod m × ZMod m) :
    score S c p - baseline S c = fluct S c p := by
  unfold fluct centered score baseline
  simp_rw [mul_sub, sum_sub_distrib]

theorem single_slope (v : ZMod m) :
    ∑ u, fluct S c (u,v) = 0 := by
  unfold fluct
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [← mul_sum]
  have e : ∑ u, centered (S j) (atRow j (u,v)) = ∑ x, centered (S j) x :=
    Fintype.sum_equiv (Equiv.addRight (j*v)) _ _ fun _ => rfl
  rw [e, sum_centered, mul_zero]

theorem mean_score {α : Type} [Fintype α] [Nonempty α] (V : α → ZMod m) :
    avg (fun p : ZMod m × α => score S c (p.1,V p.2)) = baseline S c := by
  have h : (∑ p : ZMod m × α, (score S c (p.1,V p.2) - baseline S c)) = 0 := by
    simp_rw [center_score]
    rw [Fintype.sum_prod_type, sum_comm]
    exact sum_eq_zero fun v _ => single_slope S c (V v)
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sub_eq_zero] at h
  have hp := Fintype.card_pos (α := ZMod m × α)
  unfold avg
  rw [div_eq_iff (by positivity),h,mul_comm]

theorem variance_grid {α : Type} [Fintype α] [Nonempty α] (V : α → ZMod m) :
    variance (fun p : ZMod m × α => score S c (p.1,V p.2)) =
      (∑ p : ZMod m × α, (fluct S c (p.1,V p.2))^2) /
        ((m:ℚ)*Fintype.card α) := by
  unfold variance
  rw [mean_score S c V]
  unfold avg
  simp_rw [center_score, Fintype.card_prod, ZMod.card, Nat.cast_mul]

theorem unrestricted (hs : ∀ j, TwoBands (S j)) :
    variance (score S c) ≤ weight m * ∑ j, c j ^2 := by
  have h := variance_grid S c (fun v : ZMod m => v)
  change variance (score S c) = (∑ p, (fluct S c p)^2) / ((m:ℚ)*Fintype.card (ZMod m)) at h
  have hp := NeZero.pos m
  rw [h, ZMod.card, ← pow_two, div_le_iff₀ (by positivity), mul_comm _ ((m:ℚ)^2), ← mul_assoc]
  exact raw_energy S c hs

def unitScore (p : ZMod m × (ZMod m)ˣ) := score S c (p.1,p.2)

theorem condition (hs : ∀ j, TwoBands (S j)) :
    variance (unitScore S c) ≤ (m:ℚ) / m.totient * (weight m * ∑ j, c j ^2) := by
  let emb (p : ZMod m × (ZMod m)ˣ) : ZMod m × ZMod m := (p.1,p.2)
  have hi : Function.Injective emb := by
    intro p q h
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    exact Prod.ext ha (Units.ext hb)
  have hl : ∑ p, (fluct S c (emb p))^2 ≤ ∑ p, (fluct S c p)^2 := by
    rw [← sum_image (f := fun p => (fluct S c p)^2) hi.injOn]
    exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hp := NeZero.pos m
  have ht := Nat.totient_pos.mpr hp
  unfold unitScore
  rw [variance_grid S c (fun v : (ZMod m)ˣ => (v:ZMod m)), ZMod.card_units_eq_totient,
    div_le_iff₀ (by positivity)]
  refine (hl.trans (raw_energy S c hs)).trans_eq ?_
  field_simp

/-- The factor for conditioning is paid only on the nonnegative square. -/
theorem unit_variance (hs : ∀ j, TwoBands (S j)) (hm : sigma m ≤ 4) :
    variance (unitScore S c) ≤ 32 * ∑ j, c j ^2 := by
  have hw := weight_le_sigma.trans hm
  have hr := ratio_le.trans (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℚ) ≤ 2))
  have hp : 0 ≤ weight m := sum_nonneg fun _ _ => by positivity
  have h : (m:ℚ) / m.totient * weight m ≤ 32 := by
    have he := mul_le_mul hr hw hp (by norm_num)
    linarith
  apply (condition S c hs).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq_nonneg _)

end LatinGrid

