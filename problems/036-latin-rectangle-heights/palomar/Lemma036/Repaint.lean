module

public import Lemma036.Painting
public import Lemma036.Palette
public import Lemma036.ShiftCost

@[expose] public section

open Finset
namespace LatinGrid
namespace Strip
variable {k n w s : ℕ} (g : Strip n w)

def recolor (R : LatinRectangle.Rectangle k n) (σ : Palette g.base) :
    LatinRectangle.Rectangle k n where
  pos := fun i => (R.pos i).trans σ.val
  distinctColumns := fun x => σ.val.injective.comp (R.distinctColumns x)

theorem stays (R : LatinRectangle.Rectangle k n) (σ : Palette g.base) (i : Fin k) (x : Fin n) :
    g.base ((g.recolor R σ).pos i x) = g.base (R.pos i x) := σ.property _

def offset (R : LatinRectangle.Rectangle k n) (σ : Palette g.base) (i : Fin k) (x : Fin n) :=
  (((g.recolor R σ).pos i x).val:ℚ) - g.center (g.base (R.pos i x))

theorem offset_bound (R : LatinRectangle.Rectangle k n) (σ : Palette g.base) (i : Fin k)
    (x : Fin n) : |g.offset R σ i x| ≤ w := by
  rw [offset,← g.stays R σ i x]
  exact g.native_bound _

theorem signed_offset (R : LatinRectangle.Rectangle k n) (x : Fin n)
    (c : Fin k → ℚ) (hc : ∀ i, |c i| ≤ 1) (hs : 0 < s) (hk : k ≤ s^2) :
    avg (fun σ : Palette g.base => |∑ i, c i * g.offset R σ i x|) ≤ 2*(s:ℚ)*w := by
  have hw := g.pos
  apply mean_abs_of_sq _ _ (by positivity)
  have hh := palette_variance g.base (fun p => g.center (g.base p))
    (fun _ _ h => congrArg g.center h) g.fiber_center (Nat.cast_nonneg (α:=ℚ) w)
    g.native_bound (fun i => R.pos i x) (R.distinctColumns x) c hc
  apply hh.trans
  have h : (k:ℚ) ≤ s^2 := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (w:ℚ)),
    show 0 ≤ (s:ℚ)^2*w^2 by positivity]

theorem summed_offset (R : LatinRectangle.Rectangle k n) (P : Layout k n)
    (hs : 0 < s) (hk : k ≤ s^2) :
    avg (fun σ => bill P (g.offset R σ)) ≤ 2*(n:ℚ)^2*s*w := by
  let c (x y : Fin n) (i : Fin k) := if P i x < P i y then (-1:ℚ) else 1
  have hc (x y : Fin n) (i : Fin k) : |c x y i| ≤ 1 := by unfold c; split <;> norm_num
  have h := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ =>
    g.signed_offset R x (c x y) (hc x y) hs hk
  simp only [bill,ave_sum]
  refine h.trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem recolor_cost (R : LatinRectangle.Rectangle k n) (P : Layout k n) (ω : Fin k → Coin w)
    (hb : ∀ i x, g.base (R.pos i x) = g.land (ω i) (P i x)) (σ : Palette g.base) :
    LatinRectangle.imbalance (g.recolor R σ) ≤ raw P + 136*(k:ℚ)*n*w^2 +
      bill P (g.shifts P ω) + bill P (g.offset R σ) := by
  let Y (i : Fin k) (x : Fin n) := g.center (g.base (R.pos i x))
  have h (i : Fin k) (x : Fin n) :
      |(((g.recolor R σ).pos i x).val:ℚ) - (P i x).val| ≤ 4*w := by
    apply (abs_triangle _ (Y i x) _).trans
    have h1 : |(((g.recolor R σ).pos i x).val:ℚ) - Y i x| ≤ w := g.offset_bound R σ i x
    have h2 : |Y i x - (P i x).val| ≤ 2*w := by
      unfold Y
      rw [hb]
      exact g.shift_bound _ _
    linarith only [h1,h2,Nat.cast_nonneg (α:=ℚ) w]
  have eq : (fun i x => Y i x - (P i x).val) = g.shifts P ω := by
    funext i x
    unfold Y
    rw [hb]
    rfl
  have hh := raw_bill P (g.recolor R σ).pos Y w g.pos h
  rw [eq] at hh
  exact hh

end Strip
end LatinGrid
