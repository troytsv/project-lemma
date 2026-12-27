module

public import Lemma036.Cut
public import Lemma036.Moments

@[expose] public section

open Finset
namespace LatinGrid
variable {m n : ℕ} [NeZero m]

def agg (x : Fin n) (p : Route m) (c : ZMod m → ℚ) (f : Draw m n) :=
  ∑ z, cutValue x p c z (f z)

noncomputable def signedError (x : Fin n) (c : ZMod m → ℚ) (f : Draw m n) :=
  ∑ j, c j * (((placed f j x).val:ℚ) - n / (m:ℚ) * tier (f x) j)

theorem signed_formula (x : Fin n) (c : ZMod m → ℚ) (f : Draw m n) :
    signedError x c f = agg x (f x) c f - n * ref (f x) c := by
  simp only [signedError, placed, sorted_val, mul_sub, sum_sub_distrib, mul_sum,
    ref, agg, single_eq]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

theorem agg_update (x : Fin n) (p : Route m) {c : ZMod m → ℚ} (f : Draw m n)
    (y : Fin n) (q : Route m) (hc : ∀ j, |c j| ≤ 1) :
    |agg x p c (Function.update f y q) - agg x p c f| ≤ m := by
  unfold agg
  rw [← sum_sub_distrib,sum_eq_single_of_mem y (mem_univ _),Function.update_self]
  · exact single_change x p y hc _ _
  · intro z _ hz
    rw [Function.update_of_ne hz,sub_self]

theorem agg_bias (x : Fin n) (p : Route m) {c : ZMod m → ℚ}
    (hc : ∀ j, |c j| ≤ 1) :
    |(∑ z, avg (cutValue x p c z)) - n * ref p c| ≤ n := by
  have e : (n:ℚ) * ref p c = ∑ _z : Fin n, ref p c := by simp [nsmul_eq_mul]
  rw [e,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (s:=univ) (fun z _ => single_mean x p z hc)).trans_eq (by simp))

theorem agg_cost (x : Fin n) (p : Route m) {c : ZMod m → ℚ}
    (hc : ∀ j, |c j| ≤ 1) (hm : sigma m ≤ 4) :
    avg (fun g => |agg x p c g - n * ref p c|) ≤ 4*n+3*m := by
  refine (avg_triangle _ (∑ z, avg (cutValue x p c z)) _).trans ?_
  have h := mean_abs_sum (cutValue x p c) m (fun z => single_var x p z hc hm) (Fin.pos x)
  unfold agg
  linarith only [h,agg_bias x p hc]

def patch (x y : Fin n) (a b : Route m) (g : Draw m n) :=
  Function.update (Function.update g y b) x a

theorem patch_cost {x y : Fin n} {a b : Route m} (z : Fin n) (p : Route m)
    {c : ZMod m → ℚ} (hc : ∀ j, |c j| ≤ 1) (hm : sigma m ≤ 4)
    (hz : ∀ g : Draw m n, patch x y a b g z = p) :
    avg (fun g => |signedError z c (patch x y a b g)|) ≤ 4*n+5*m := by
  have h (g : Draw m n) :
      |signedError z c (patch x y a b g)| ≤ 2*m + |agg z p c g - n * ref p c| := by
    rw [signed_formula,hz]
    refine (abs_triangle _ (agg z p c g) _).trans (add_le_add_left ?_ _)
    refine (abs_triangle _ (agg z p c (Function.update g y b)) _).trans ?_
    rw [two_mul]
    exact add_le_add (agg_update _ _ _ x a hc) (agg_update _ _ _ y b hc)
  refine (ave_mono h).trans ?_
  rw [ave_add,ave_const]
  linarith only [agg_cost z p hc hm]

end LatinGrid
