module

public import Lemma039.LatinBTTranslate
public import Lemma039.SumStar

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

variable {p : ℕ}

def fieldCorr [NeZero p] (x y : ℝ) (q : ZMod p) : ℝ :=
  (∑ s : ZMod p, saw (x + arg s) * saw (y + arg (q*s))) / (p:ℝ)

theorem arg_scale [NeZero p] (a : ℕ) (s : ZMod p) :
    Period ((a:ℝ) * arg s) (arg ((a:ZMod p)*s)) := by
  simpa only [Nat.cast_mul,ZMod.natCast_zmod_val, arg, mul_div_assoc] using
    arg_nat p (a*s.val)

variable [Fact p.Prime]

theorem field_change {j : ZMod p} (hj : j ≠ 0) {a : ℕ} (ha : (a:ZMod p) ≠ 0)
    (l : ZMod p) (x y : ℝ) :
    (∑ s : ZMod p, saw (a*(x+arg (j*s))) * saw (a*(y+arg (l*s)))) / (p:ℝ)
      = fieldCorr (a*x) (a*y) (l/j) := by
  unfold fieldCorr
  apply congrArg (· / (p:ℝ))
  let f (s : ZMod p) := saw (a*x + arg s) * saw (a*y + arg (l/j*s))
  let e := Equiv.mulLeft₀ ((a:ZMod p)*j) (mul_ne_zero ha hj)
  refine Eq.trans ?_ (Equiv.sum_comp e f)
  apply sum_congr rfl
  intro s _
  change _ = saw (a*x + arg ((a:ZMod p)*j*s)) * saw (a*y + arg (l/j*((a:ZMod p)*j*s)))
  have eq : l/j*((a:ZMod p)*j*s) = (a:ZMod p)*(l*s) := by field_simp
  rw [eq,mul_assoc (a:ZMod p),mul_add,mul_add]
  exact congrArg₂ (· * ·) (saw_period ((Period.refl _).add (arg_scale a (j*s))))
    (saw_period ((Period.refl _).add (arg_scale a (l*s))))

variable {m : ℕ} [NeZero m]

theorem ord_unit (hp : m < p) (w : ZMod m) : (ord w : ZMod p) ≠ 0 := by
  have h : ord w < p := lt_of_le_of_lt (Nat.div_le_self m (w.val.gcd m)) hp
  intro hz
  have he := congrArg ZMod.val hz
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt h,ZMod.val_zero] at he
  exact (ord_pos w).ne' he

theorem collapse (hp : m < p) (b c : H m) {j : ZMod p} (hj : j ≠ 0) (l : ZMod p) :
    corr b c j l =
      ((∑ v : H m, fieldCorr (ord (det b c) * theta b v)
        (ord (det b c) * theta c v) (l/j)) / (m:ℝ)^2) / (ord (det b c) : ℝ)^2 := by
  rw [translation,← ord_additive]
  simp only [field_change hj (ord_unit hp (det b c))]

end LatinBetween
end
