module

public import Lemma039.Pair
public import Lemma039.Spread

@[expose] public section

open Finset
namespace LatinGrid
variable {m : ℕ} [NeZero m]

/-- Unnormalized pair moment on the original affine samples. -/
def moment (j l : ZMod m) (f g : ZMod m → ℚ) :=
  ∑ p, f (atRow j p) * g (atRow l p)

theorem moment_classes (j l : ZMod m) (f g : ZMod m → ℚ) :
    moment j l f g = lag j l *
      ∑ r ∈ range (lag j l),
        (∑ x ∈ slice univ (lag j l) r, f x) * (∑ y ∈ slice univ (lag j l) r, g y) := by
  let d := lag j l
  let F (p : ZMod m × ZMod m) := (atRow j p, atRow l p)
  have aux (x y : ZMod m) :
      (∑ p ∈ univ.filter (fun p => F p = (x,y)), f (atRow j p) * g (atRow l p)) =
        if y.val % d = x.val % d then d * (f x * g y) else 0 := by
    simp only [F, Prod.mk.injEq]
    rw [sum_congr (g := fun _ => f x * g y) rfl (fun p hp => by
      obtain ⟨hx,hy⟩ := (mem_filter.mp hp).2
      rw [hx,hy]), sum_const, nsmul_eq_mul, pair_law]
    unfold d
    by_cases h : x.val % lag j l = y.val % lag j l
    · simp [h]
    · simp [h, Ne.symm h]
  have hs (x : ZMod m) :
      (∑ y : ZMod m, if y.val % d = x.val % d then d * (f x * g y) else 0) =
      d * (f x * ∑ y ∈ slice univ d (x.val % d), g y) := by
    rw [← sum_filter, mul_sum, mul_sum]
    rfl
  unfold moment
  rw [← sum_fiberwise univ F, Fintype.sum_prod_type]
  simp_rw [aux, hs]
  rw [← mul_sum]
  congr 1
  rw [← sum_fiberwise_of_maps_to (g := fun x : ZMod m => x.val % d)
    (t := range d) (fun x _ => mem_range.mpr (Nat.mod_lt _ (lag_pos j l)))]
  apply sum_congr rfl
  intro r _
  rw [sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

theorem pair_energy (j l : ZMod m) {S T : Finset (ZMod m)}
    (hS : TwoBands S) (hT : TwoBands T) (a b : ℚ) :
    2 * (a * b * moment j l (centered S) (centered T)) ≤
      (lag j l : ℚ)^2 * (a^2 + b^2) := by
  let d := lag j l
  rw [moment_classes]
  change 2 * (a*b*((d:ℚ) * ∑ r ∈ range d, dev S d r * dev T d r)) ≤ _
  have h : (2*(a*b)) * (∑ r ∈ range d, dev S d r * dev T d r) ≤
      a^2 * (∑ r ∈ range d, (dev S d r)^2) + b^2 * (∑ r ∈ range d, (dev T d r)^2) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun r _ => by
      linarith [sq_nonneg (a*dev S d r - b*dev T d r)]
  have h' := h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (dev_energy hS (lag_dvd j l)) (sq_nonneg a))
    (mul_le_mul_of_nonneg_left (dev_energy hT (lag_dvd j l)) (sq_nonneg b)))
  have e := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℚ) d)
  unfold d at *
  linarith

end LatinGrid

