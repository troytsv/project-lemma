import PPBound

/- Adapted from the factor replacement argument of Project Lemma 043, PPBound.lean.
MIT License

Copyright (c) 2026 Troy Valiyaparampil

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

noncomputable section

namespace TwoTests

open Finset PrimePowerSum

universe u

section Replacement

variable {G J : Type*} [AddCommGroup G]

private theorem stable_add (p : ℕ) {w : AddMonoidAlgebra (ZMod p) G} {x y : G}
    (hx : w * mono p x = w) (hy : w * mono p y = w) :
    w * mono p (x + y) = w := by
  have hm : mono p (x + y) = mono p x * mono p y := by
    rw [mono, mono, mono, AddMonoidAlgebra.single_mul_single, mul_one]
  rw [hm, ← mul_assoc, hx, hy]

private theorem switch_one [Fintype J] [DecidableEq J] (p : ℕ)
    (w : AddMonoidAlgebra (ZMod p) G) (x : G) (g : J → G)
    (sp : ∃ c : J → ℕ, ∑ j, c j • g j = x)
    (h : w * diff p x ≠ 0) :
    ∃ j : J, w * diff p (g j) ≠ 0 := by
  obtain ⟨c, hc⟩ := sp
  by_contra hnone
  have he : ∀ j : J, w * mono p (g j) = w := by
    intro j
    by_contra hj
    apply hnone
    refine ⟨j, ?_⟩
    rw [diff, mul_sub, mul_one]
    exact sub_ne_zero.mpr hj
  have hz : w * mono p (0 : G) = w := by
    rw [mono, ← AddMonoidAlgebra.one_def, mul_one]
  have hm : ∀ j : J, ∀ k : ℕ, w * mono p (k • g j) = w := by
    intro j k
    induction k with
    | zero => simpa only [zero_smul] using hz
    | succ k ih =>
      rw [succ_nsmul]
      exact stable_add p ih (he j)
  have hs : ∀ s : Finset J, w * mono p (∑ j ∈ s, c j • g j) = w := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [sum_empty] using hz
    | @insert j s hj ih =>
      rw [sum_insert hj]
      exact stable_add p (hm j _) ih
  have hx := hs univ
  rw [hc] at hx
  apply h
  rw [diff, mul_sub, mul_one, hx, sub_self]

/-- A choice for every position, even when the selected subfamily is empty. -/
private theorem switch_all {ι : Type*} [Fintype J] [DecidableEq J] (p : ℕ)
    (b : ι → G) (axes : ι → J → G)
    (sp : ∀ i, ∃ c : J → ℕ, ∑ j, c j • axes i j = b i) (init : ι → J)
    (s : Finset ι) (w : AddMonoidAlgebra (ZMod p) G)
    (h : w * factors p b s ≠ 0) :
    ∃ f : ι → J, w * factors p (fun i => axes i (f i)) s ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    refine ⟨init, ?_⟩
    simpa only [factors, prod_empty] using h
  | @insert i s hi ih =>
    rw [factors_insert p b hi, mul_comm (diff p (b i)), ← mul_assoc] at h
    obtain ⟨j, hj⟩ := switch_one p (w * factors p b s) (b i) (axes i) (sp i) h
    rw [mul_right_comm] at hj
    obtain ⟨f, hf⟩ := ih (w * diff p (axes i j)) hj
    let g : ι → J := fun k => if k = i then j else f k
    have heq : factors p (fun k => axes k (g k)) s =
        factors p (fun k => axes k (f k)) s := by
      unfold factors
      refine prod_congr rfl fun k hk => ?_
      have hki : k ≠ i := fun e => hi (e ▸ hk)
      dsimp only [g]
      rw [ite_eq_right hki]
    have hgi : g i = j := ite_eq_left rfl
    refine ⟨g, ?_⟩
    rw [factors_insert p _ hi, heq, ← mul_assoc, hgi]
    exact hf

end Replacement

section Coordinates

variable {J : Type u}

private abbrev Residues (p : ℕ) (a : J → ℕ) := (j : J) → ZMod (p ^ a j)

private def axis [DecidableEq J] (p : ℕ) (a : J → ℕ) (j : J) : Residues p a :=
  fun k => if j = k then 1 else 0

private theorem expand [Fintype J] [DecidableEq J] {p : ℕ} [Fact p.Prime]
    (a : J → ℕ) (x : Residues p a) (v : J → ℕ)
    (hv : ∀ j, ∃ c : ZMod (p ^ a j), x j = (p ^ v j) • c) :
    ∃ c : J → ℕ, ∑ j, c j • ((p ^ v j) • axis p a j) = x := by
  let (j : J) : NeZero (p ^ a j) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let z := fun j => Classical.choose (hv j)
  have hz : ∀ j, x j = (p ^ v j) • z j := fun j => Classical.choose_spec (hv j)
  refine ⟨fun j => (z j).val, ?_⟩
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · change (z k).val • ((p ^ v k) • axis p a k k) = x k
    rw [axis, ite_eq_left rfl, smul_comm (z k).val (p ^ v k), nsmul_one,
      ZMod.natCast_zmod_val, hz k]
  · intro j _ hj
    change (z j).val • ((p ^ v j) • axis p a j k) = 0
    rw [axis, ite_eq_right hj, smul_zero, smul_zero]
  · intro h
    exact (h (mem_univ k)).elim

private theorem frob {G : Type*} [AddCommGroup G] {p : ℕ} [Fact p.Prime]
    (x : G) (v : ℕ) : diff p ((p ^ v) • x) = diff p x ^ (p ^ v) := by
  let : CharP (AddMonoidAlgebra (ZMod p) G) p :=
    ⟨fun k => by
      rw [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_eq_zero,
          ZMod.natCast_eq_zero_iff]⟩
  simp only [diff, sub_pow_char_pow (p := p), mono, AddMonoidAlgebra.single_pow, one_pow]

private theorem axis_zero [DecidableEq J] {p : ℕ} [Fact p.Prime]
    (a : J → ℕ) (j : J) : diff p (axis p a j) ^ (p ^ a j) = 0 := by
  have he : (p ^ a j) • axis p a j = 0 := by
    funext k
    change (p ^ a j) • axis p a j k = 0
    by_cases hk : j = k
    · subst k
      rw [axis, ite_eq_left rfl, nsmul_one, ZMod.natCast_self]
    · rw [axis, ite_eq_right hk, smul_zero]
  rw [← frob, he, diff, mono, ← AddMonoidAlgebra.one_def, sub_self]

private theorem scaled_product {ι R : Type*} [CommMonoid R] (s : Finset ι)
    (u : ι → R) (r : R) (w : ι → ℕ) (h : ∀ i ∈ s, u i = r ^ w i) :
    (∏ i ∈ s, u i) = r ^ ∑ i ∈ s, w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, pow_add, h i (mem_insert_self ..),
      ih (fun k hk => h k (mem_insert_of_mem hk))]

end Coordinates

/-- Send each factor to one coordinate with its full prescribed cost. -/
theorem one_side :
  ∀ {J : Type u} [Fintype J] [DecidableEq J] (p : ℕ), p.Prime →
    ∀ (a : J → ℕ) (N : ℕ) (b : Fin N → (j : J) → ZMod (p ^ a j))
      (v : Fin N → J → ℕ) (T : Finset (Fin N)),
      (∀ i, b i ≠ 0) →
      (∀ i j, ∃ c : ZMod (p ^ a j), b i j = (p ^ v i j) • c) →
      (∏ i ∈ T, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)) ≠ 0 →
      ∃ f : Fin N → J, ∀ j, (∑ i ∈ T.filter (fun i => f i = j), p ^ v i j) ≤ p ^ a j - 1 := by
  intro J instJ deq p hp a N b v T hb hdiv hP
  let : Fact p.Prime := ⟨hp⟩
  have someAxis : ∀ i, ∃ j, b i j ≠ 0 := by
    intro i
    by_contra hz
    apply hb i
    funext j
    exact Classical.byContradiction (fun h => hz ⟨j, h⟩)
  let init := fun i => Classical.choose (someAxis i)
  let axes (i : Fin N) (j : J) := (p ^ v i j) • axis p a j
  have hn : factors p b T ≠ 0 := hP
  obtain ⟨f, hf⟩ := switch_all p b axes (fun i => expand a (b i) (v i) (hdiv i))
    init T 1 (by rwa [one_mul])
  rw [one_mul] at hf
  refine ⟨f, ?_⟩
  intro j
  let t := T.filter fun i => f i = j
  let U (i : Fin N) := diff p (axes i (f i))
  have hpow : (∏ i ∈ t, U i) = diff p (axis p a j) ^ (∑ i ∈ t, p ^ v i j) := by
    refine scaled_product t U _ (fun i => p ^ v i j) ?_
    intro i hi
    have hij : f i = j := (mem_filter.mp hi).2
    dsimp only [U, axes]
    rw [hij, frob]
  by_contra hbad
  have ht : p ^ a j ≤ ∑ i ∈ t, p ^ v i j := by
    dsimp only [t]
    omega
  have hd := Finset.prod_dvd_prod_of_subset t T U (filter_subset _ _)
  rw [hpow] at hd
  have hz := (pow_dvd_pow (diff p (axis p a j)) ht).trans hd
  rw [axis_zero] at hz
  exact hf (zero_dvd_iff.mp hz)

end TwoTests
