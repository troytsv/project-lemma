import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Data.ZMod.Basic

/-!
A direct form of the classical group-algebra bound for a finite abelian p-group
in the case of equal cyclic factors. See Olson (1969), and Gao, Peng and Zhong
(2013), Lemma 3.10(1). We replace one factor at a time in a nonzero product.
-/

noncomputable section

namespace PrimePowerSum

open Finset

abbrev Vec (r n : ℕ) := Fin r → ZMod n

section Differences

variable {G ι : Type*} [AddCommGroup G]

def mono (p : ℕ) (x : G) : AddMonoidAlgebra (ZMod p) G :=
  AddMonoidAlgebra.single x 1

def diff (p : ℕ) (x : G) := mono p x - 1

def factors (p : ℕ) (b : ι → G) (s : Finset ι) :=
  ∏ i ∈ s, diff p (b i)

theorem factors_insert [DecidableEq ι] (p : ℕ) (b : ι → G)
    {i : ι} {s : Finset ι} (hi : i ∉ s) :
    factors p b (insert i s) = diff p (b i) * factors p b s :=
  Finset.prod_insert hi

private theorem stable_add (p : ℕ) {w : AddMonoidAlgebra (ZMod p) G} {x y : G}
    (hx : w * mono p x = w) (hy : w * mono p y = w) :
    w * mono p (x + y) = w := by
  have hm : mono p (x + y) = mono p x * mono p y := by
    rw [mono, mono, mono, AddMonoidAlgebra.single_mul_single, mul_one]
  rw [hm, ← mul_assoc, hx, hy]

end Differences

section Coordinates

variable {r n : ℕ}

theorem nsmul_vec (x : Vec r n) : n • x = 0 := by
  funext j
  change n • x j = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem period_power {p a : ℕ} [Fact p.Prime] (hn : n = p ^ a)
    (x : Vec r n) : diff p x ^ n = 0 := by
  subst n
  let : CharP (AddMonoidAlgebra (ZMod p) (Vec r (p ^ a))) p :=
    ⟨fun k => by
      rw [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_eq_zero,
          ZMod.natCast_eq_zero_iff]⟩
  rw [diff, sub_pow_char_pow (p := p), mono, AddMonoidAlgebra.single_pow,
      nsmul_vec, one_pow, ← AddMonoidAlgebra.one_def, one_pow, sub_self]

private def axis (n : ℕ) (j : Fin r) : Vec r n :=
  fun k => if j = k then 1 else 0

private theorem expand_axes [NeZero n] (x : Vec r n) :
    ∑ j : Fin r, (x j).val • axis n j = x := by
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · change (x k).val • axis n k k = x k
    rw [axis, ite_eq_left rfl, nsmul_one, ZMod.natCast_zmod_val]
  · intro j _ hj
    change (x j).val • axis n j k = 0
    rw [axis, ite_eq_right hj, smul_zero]
  · intro h
    exact (h (mem_univ k)).elim

/-- If a right factor can keep the product nonzero, some coordinate can too. -/
private theorem switch_one [NeZero n] (p : ℕ)
    (w : AddMonoidAlgebra (ZMod p) (Vec r n)) (x : Vec r n)
    (h : w * diff p x ≠ 0) :
    ∃ j : Fin r, w * diff p (axis n j) ≠ 0 := by
  by_contra hnone
  have he : ∀ j : Fin r, w * mono p (axis n j) = w := by
    intro j
    by_contra hj
    apply hnone
    refine ⟨j, ?_⟩
    rw [diff, mul_sub, mul_one]
    exact sub_ne_zero.mpr hj
  have hz : w * mono p (0 : Vec r n) = w := by
    rw [mono, ← AddMonoidAlgebra.one_def, mul_one]
  have hm : ∀ j : Fin r, ∀ k : ℕ, w * mono p (k • axis n j) = w := by
    intro j k
    induction k with
    | zero => simpa only [zero_smul] using hz
    | succ k ih =>
      rw [succ_nsmul]
      exact stable_add p ih (he j)
  have hs : ∀ s : Finset (Fin r), w * mono p (∑ j ∈ s, (x j).val • axis n j) = w := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [sum_empty] using hz
    | @insert j s hj ih =>
      rw [sum_insert hj]
      exact stable_add p (hm j _) ih
  have hx := hs univ
  rw [expand_axes] at hx
  apply h
  rw [diff, mul_sub, mul_one, hx, sub_self]

/-- Each index is assigned one coordinate. Distinct occurrences can choose the same one. -/
private theorem switch_all {ι : Type*} [NeZero n] (p : ℕ) (hr : 0 < r)
    (b : ι → Vec r n) (s : Finset ι) (w : AddMonoidAlgebra (ZMod p) (Vec r n))
    (h : w * factors p b s ≠ 0) :
    ∃ f : ι → Fin r, w * factors p (fun i => axis n (f i)) s ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    refine ⟨fun _ => ⟨0, hr⟩, ?_⟩
    simpa only [factors, prod_empty] using h
  | @insert i s hi ih =>
    rw [factors_insert p b hi, mul_comm (diff p (b i)), ← mul_assoc] at h
    obtain ⟨j, hj⟩ := switch_one p (w * factors p b s) (b i) h
    rw [mul_right_comm] at hj
    obtain ⟨f, hf⟩ := ih (w * diff p (axis n j)) hj
    let g : ι → Fin r := fun k => if k = i then j else f k
    have heq : factors p (fun k => axis n (g k)) s =
        factors p (fun k => axis n (f k)) s := by
      unfold factors
      refine prod_congr rfl fun k hk => ?_
      have hki : k ≠ i := fun e => hi (e ▸ hk)
      dsimp only [g]
      rw [ite_eq_right hki]
    have hgi : g i = j := ite_eq_left rfl
    refine ⟨g, ?_⟩
    rw [factors_insert p _ hi, heq, ← mul_assoc, hgi]
    exact hf

theorem length_of_nonzero {p a : ℕ} [Fact p.Prime] {ι : Type*}
    (hn : n = p ^ a) (hr : 0 < r) (b : ι → Vec r n)
    (s : Finset ι) (h : factors p b s ≠ 0) : s.card ≤ r * (n - 1) := by
  classical
  have hn0 : n ≠ 0 := by
    rw [hn]
    exact pow_ne_zero a (Fact.out : p.Prime).ne_zero
  let : NeZero n := ⟨hn0⟩
  obtain ⟨f, hf⟩ := switch_all p hr b s 1 (by rwa [one_mul])
  rw [one_mul] at hf
  have each : ∀ j : Fin r, (s.filter (fun i => f i = j)).card ≤ n - 1 := by
    intro j
    let t := s.filter fun i => f i = j
    by_contra hlarge
    have ht : n ≤ t.card := by
      dsimp only [t]
      omega
    let u : ι → AddMonoidAlgebra (ZMod p) (Vec r n) :=
      fun i => diff p (axis n (f i))
    have hpow : (∏ i ∈ t, u i) = diff p (axis n j) ^ t.card := by
      apply Finset.prod_eq_pow_card
      intro i hi
      have hij := (mem_filter.mp hi).2
      dsimp only [u]
      rw [hij]
    have hd := Finset.prod_dvd_prod_of_subset t s u (filter_subset _ _)
    rw [hpow] at hd
    have hz := (pow_dvd_pow (diff p (axis n j)) ht).trans hd
    rw [period_power hn] at hz
    exact hf (zero_dvd_iff.mp hz)
  calc
    s.card = ∑ j : Fin r, (s.filter (fun i => f i = j)).card :=
      Finset.card_eq_sum_card_fiberwise (f := f) (fun _ _ => mem_univ _)
    _ ≤ ∑ _j : Fin r, (n - 1) := Finset.sum_le_sum (fun j _ => each j)
    _ = r * (n - 1) := by simp

end Coordinates

end PrimePowerSum
