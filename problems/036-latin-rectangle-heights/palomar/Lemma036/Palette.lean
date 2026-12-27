module

public import Lemma036.Factor
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section

open Finset
namespace LatinGrid
variable {n b k : ℕ}

/-- All simultaneous relabellings of columns within their bins.
The subtype inherits the finite enumeration of permutations. -/
abbrev Palette (bin : Fin n → Fin b) :=
  {σ : Equiv.Perm (Fin n) // ∀ x, bin (σ x) = bin x}

instance paletteNonempty (bin : Fin n → Fin b) : Nonempty (Palette bin) :=
  ⟨⟨Equiv.refl _, fun _ => rfl⟩⟩

private def paletteSwap {bin : Fin n → Fin b} {y z : Fin n} (h : bin y = bin z) :
    Equiv.Perm (Palette bin) :=
  let g : Palette bin → Palette bin := fun σ =>
    ⟨(Equiv.swap y z).trans σ.val, by
      intro x
      rw [Equiv.trans_apply, σ.property]
      exact Equiv.apply_swap_eq_self (v := bin) (i := y) (j := z) h x⟩
  have hg : Function.Involutive g := by
    intro σ
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change σ.val (Equiv.swap y z (Equiv.swap y z x)) = σ.val x
    rw [Equiv.swap_apply_self]
  ⟨g, g, hg, hg⟩

private def palCov (bin : Fin n → Fin b) (f : Fin n → ℚ) (x y : Fin n) : ℚ :=
  avg fun σ : Palette bin => f (σ.val x) * f (σ.val y)

private theorem pal_exchange {bin : Fin n → Fin b} (f : Fin n → ℚ) {x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : bin y = bin z) :
    palCov bin f x y = palCov bin f x z := by
  unfold palCov
  rw [ave_perm (paletteSwap (bin := bin) hyz) (fun σ : Palette bin => f (σ.val x) * f (σ.val y))]
  apply congrArg avg
  funext σ
  change f (σ.val (Equiv.swap y z x)) * f (σ.val (Equiv.swap y z y)) = _
  rw [Equiv.swap_apply_of_ne_of_ne hxy hxz, Equiv.swap_apply_left]

private theorem pal_fiber (bin : Fin n → Fin b) (f : Fin n → ℚ)
    (h0 : ∀ d, ∑ y ∈ univ.filter (fun y => bin y = d), f y = 0) (x : Fin n) (d : Fin b) :
    ∑ y ∈ univ.filter (fun y => bin y = d), palCov bin f x y = 0 := by
  have hs (σ : Palette bin) :
      ∑ y ∈ univ.filter (fun y => bin y = d), f (σ.val y) = 0 := by
    have he := Equiv.sum_comp σ.val (fun y => if bin y = d then f y else 0)
    simp only [σ.property, ← sum_filter] at he
    exact he.trans (h0 d)
  unfold palCov
  rw [← ave_sum _ (fun (σ : Palette bin) y => f (σ.val x) * f (σ.val y))]
  simp only [← mul_sum, hs, mul_zero, ave_const]

private theorem pal_diag (bin : Fin n → Fin b) (f : Fin n → ℚ) (x : Fin n) :
    0 ≤ palCov bin f x x := by
  unfold palCov
  rw [← ave_const (α := Palette bin) 0]
  exact ave_mono fun _ => mul_self_nonneg _

/-- A positive off-diagonal term would make its whole bin nonnegative,
with a strictly positive summand, contradicting the fixed zero total. -/
private theorem pal_off (bin : Fin n → Fin b) (f : Fin n → ℚ)
    (h0 : ∀ d, ∑ y ∈ univ.filter (fun y => bin y = d), f y = 0)
    {x y : Fin n} (hxy : x ≠ y) : palCov bin f x y ≤ 0 := by
  apply le_of_not_gt
  intro h
  have hn : ∀ z ∈ univ.filter (fun z => bin z = bin y), 0 ≤ palCov bin f x z := by
    intro z hz
    by_cases hxz : x = z
    · rw [← hxz]
      exact pal_diag bin f x
    rw [← pal_exchange (bin := bin) f hxy hxz (mem_filter.mp hz).2.symm]
    exact h.le
  have hl := single_le_sum (f := palCov bin f x) hn (mem_filter.mpr ⟨mem_univ y, rfl⟩)
  rw [pal_fiber bin f h0] at hl
  exact h.not_ge hl

private theorem pal_row (bin : Fin n → Fin b) (f : Fin n → ℚ)
    (h0 : ∀ d, ∑ y ∈ univ.filter (fun y => bin y = d), f y = 0)
    {w : ℚ} (hw : 0 ≤ w) (hf : ∀ y, |f y| ≤ w) (x : Fin n) :
    (∑ y, |palCov bin f x y|) ≤ 2 * w^2 := by
  have hz : ∑ y, palCov bin f x y = 0 := by
    rw [← sum_fiberwise univ bin]
    exact sum_eq_zero fun d _ => pal_fiber bin f h0 x d
  have hd : palCov bin f x x ≤ w^2 := by
    unfold palCov
    apply ave_le
    intro σ
    rw [← sq]
    exact sq_le_sq.mpr ((hf (σ.val x)).trans_eq (abs_of_nonneg hw).symm)
  have he (y : Fin n) : |palCov bin f x y| =
      (if x = y then 2 * palCov bin f x y else 0) - palCov bin f x y := by
    by_cases h : x = y
    · subst y
      rw [ite_eq_left rfl, abs_of_nonneg (pal_diag bin f x)]
      ring
    rw [ite_eq_right h, zero_sub, abs_of_nonpos (pal_off bin f h0 h)]
  simp_rw [he]
  rw [sum_sub_distrib, hz, sub_zero, Fintype.sum_ite_eq]
  exact mul_le_mul_of_nonneg_left hd (by norm_num)

/-- Sampling distinct positions with arbitrary signed weights. For a single
two-column bin and weights 1 and -1, the bound is attained at w = 1/2. -/
theorem palette_variance (bin : Fin n → Fin b) (C : Fin n → ℚ)
    (hC : ∀ x y, bin x = bin y → C x = C y)
    (h0 : ∀ d, ∑ x ∈ univ.filter (fun x => bin x = d), ((x.val : ℚ) - C x) = 0)
    {w : ℚ} (hw : 0 ≤ w) (hf : ∀ x : Fin n, |(x.val : ℚ) - C x| ≤ w)
    (p : Fin k → Fin n) (hp : Function.Injective p)
    (c : Fin k → ℚ) (hc : ∀ i, |c i| ≤ 1) :
    avg (fun σ : Palette bin => (∑ i, c i * (((σ.val (p i)).val : ℚ) - C (p i)))^2) ≤
      2 * (k : ℚ) * w^2 := by
  let f (x : Fin n) : ℚ := (x.val : ℚ) - C x
  have he (σ : Palette bin) (x : Fin n) :
      ((σ.val x).val : ℚ) - C x = f (σ.val x) := by
    unfold f
    rw [hC _ _ (σ.property x)]
  simp_rw [he]
  calc
    _ = ∑ i, ∑ j, c i * c j * palCov bin f (p i) (p j) := by
      simp only [sq, sum_mul_sum, ave_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      unfold palCov
      rw [← ave_mul]
      apply congrArg avg
      funext σ
      exact mul_mul_mul_comm _ _ _ _
    _ ≤ ∑ _i : Fin k, 2 * w^2 := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ j, |palCov bin f (p i) (p j)| := by
          apply sum_le_sum
          intro j _
          have h := mul_le_mul (hc i) (hc j) (abs_nonneg _) (by norm_num : (0 : ℚ) ≤ 1)
          rw [← abs_mul, one_mul] at h
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq (one_mul _)
        _ ≤ ∑ y, |palCov bin f (p i) y| := by
          rw [← sum_image (f := fun y => |palCov bin f (p i) y|) hp.injOn]
          exact sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
        _ ≤ 2 * w^2 := pal_row bin f h0 hw hf (p i)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end LatinGrid
