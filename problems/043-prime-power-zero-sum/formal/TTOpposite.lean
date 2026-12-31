import PPAnchor

/- Adapted from PPAnchor and PPCoset, Project Lemma 043. The cancelling
sets are motivated by Li, Ling, Sun and Zhu, Lemma 3.2(i), and Ava's
identity-coefficient argument. We use a separate period for each term.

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

namespace TwoTests

open Finset PrimePowerSum

section Opposite

variable {G H ι : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq ι]

/-- The sum on an actual set of indices is forced by any disjoint cancelling set. -/
private theorem lift_cancel (b : ι → G) (g : ι → H)
    (hbad : ∀ s : Finset ι, ∑ j ∈ s, b j = 0 → ∑ j ∈ s, g j = 0)
    (u v : Finset ι) (hdis : Disjoint u v)
    (hc : ∑ j ∈ v, b j = -(∑ j ∈ u, b j)) :
    (∑ j ∈ u, g j) + ∑ j ∈ v, g j = 0 := by
  rw [← sum_union hdis]
  apply hbad
  rw [sum_union hdis, hc, add_neg_cancel]

variable [Fintype ι]

private theorem of_local_periods (b : ι → G) (g : ι → H)
    (ho : Opposite b) (hp : ∀ i, ∃ n : ℕ, n • b i = 0 ∧ n • g i ≠ 0) :
    ∃ s : Finset ι, s.Nonempty ∧ ∑ j ∈ s, b j = 0 ∧ ∑ j ∈ s, g j ≠ 0 := by
  classical
  by_contra h
  have hbad : ∀ s : Finset ι, ∑ j ∈ s, b j = 0 → ∑ j ∈ s, g j = 0 := by
    intro s hs
    by_cases he : s.Nonempty
    · by_contra hn
      exact h ⟨s, he, hs, hn⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, sum_empty]
  obtain ⟨i, t, x, hit, hcoset⟩ := ho
  let R := univ \ t
  have hi : i ∈ R := mem_sdiff.mpr ⟨mem_univ _, hit⟩
  have hsub : ∀ u ⊆ R.erase i, u ⊆ R := fun _ hu => hu.trans (erase_subset i R)
  have hdet : ∀ (k : ℕ) (u v : Finset ι), u ⊆ R → v ⊆ R →
      ∑ j ∈ u, b j = x + k • b i → ∑ j ∈ v, b j = x + k • b i →
      ∑ j ∈ u, g j = ∑ j ∈ v, g j := by
    intro k u v hu hv hbu hbv
    obtain ⟨c, hc, hbc⟩ := (hcoset k).2
    have hd : ∀ z ⊆ R, Disjoint z c := by
      intro z hz
      exact disjoint_left.mpr fun _ hj hk => (mem_sdiff.mp (hz hj)).2 (hc hk)
    have huc := lift_cancel b g hbad u c (hd u hu) (by rw [hbu, hbc])
    have hvc := lift_cancel b g hbad v c (hd v hv) (by rw [hbv, hbc])
    exact add_right_cancel (huc.trans hvc.symm)
  obtain ⟨start, hstart, hs⟩ := (hcoset 0).1
  rw [zero_smul, add_zero] at hs
  -- For each new step use a fresh representative omitting i.
  have move : ∀ (k : ℕ) (u : Finset ι), u ⊆ R.erase i →
      ∑ j ∈ u, b j = x + k • b i →
      ∑ j ∈ u, g j = (∑ j ∈ start, g j) + k • g i := by
    intro k
    induction k with
    | zero =>
      intro u hu hbu
      rw [zero_smul, add_zero]
      exact hdet 0 u start (hsub _ hu) (hsub _ hstart) hbu
        (by rw [zero_smul, add_zero, hs])
    | succ k ih =>
      intro u hu hbu
      obtain ⟨v, hv, hbv⟩ := (hcoset k).1
      have hiv : i ∉ v := fun hm => (mem_erase.mp (hv hm)).1 rfl
      have hnext : ∑ j ∈ insert i v, b j = x + (k + 1) • b i := by
        rw [sum_insert hiv, hbv, succ_nsmul, add_comm (b i), add_assoc]
      rw [hdet (k + 1) u (insert i v) (hsub _ hu) (insert_subset hi (hsub _ hv)) hbu hnext,
          sum_insert hiv, ih v hv hbv, succ_nsmul, add_comm (g i), add_assoc]
  obtain ⟨n, hperiod, hadm⟩ := hp i
  have hret := move n start hstart (by rw [hperiod, add_zero, hs])
  exact hadm (add_left_cancel (hret.symm.trans (add_zero _).symm))

/-- Failure of the coset condition produces two nonvanishing products
on complementary sets. The first set uses the identity coefficient. -/
private theorem split_of_no_coset (p : ℕ) [Fact p.Prime] (b : ι → G)
    (hno : ¬ Opposite b) :
    ∃ t : Finset ι, factors p b t ≠ 0 ∧ factors p b (univ \ t) ≠ 0 := by
  classical
  obtain ⟨t, ht, hcancel⟩ := anchor p b
  refine ⟨t, fun hz => ht (by simp [tally, hz]), ?_⟩
  let R := univ \ t
  intro hzero
  apply hno
  let choices := R.powerset.filter (fun a => ∃ x, tally p b a x ≠ 0)
  have he : choices.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), 0, ?_⟩⟩
    simp [tally, factors]
  obtain ⟨a, ha, hupper⟩ := choices.exists_max_image Finset.card he
  obtain ⟨haR, x, hx⟩ := mem_filter.mp ha
  have has := mem_powerset.mp haR
  have hlt : a.card < R.card := by
    apply card_lt_card
    refine ⟨has, fun hRa => ?_⟩
    have eq : a = R := Subset.antisymm has hRa
    have hz : factors p b R = 0 := hzero
    exact hx (by simp [tally, eq, hz])
  obtain ⟨i, hiR, hi⟩ := exists_mem_notMem_of_card_lt_card hlt
  have zero : ∀ z : G, tally p b (insert i a) z = 0 := by
    intro z
    by_contra hn
    have hl := hupper (insert i a)
      (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hiR has), z, hn⟩)
    rw [card_insert_of_notMem hi] at hl
    omega
  have invariant : ∀ z : G, tally p b a (z + b i) = tally p b a z := by
    intro z
    have hz := zero (z + b i)
    rw [tally_insert p b hi, add_sub_cancel_right] at hz
    exact (sub_eq_zero.mp hz).symm
  refine ⟨i, t, x, (mem_sdiff.mp hiR).2, ?_⟩
  intro k
  have hsurv : tally p b a (x + k • b i) ≠ 0 := by
    induction k with
    | zero => simpa only [zero_smul, add_zero] using hx
    | succ k ih => rwa [succ_nsmul, ← add_assoc, invariant]
  obtain ⟨u, hu, heq⟩ := realized p b a _ hsurv
  have hur := hu.trans has
  have hsub : u ⊆ R.erase i := by
    intro j hj
    exact mem_erase.mpr ⟨fun eq => hi (eq ▸ hu hj), hur hj⟩
  refine ⟨⟨u, hsub, heq⟩, ?_⟩
  rw [← heq]
  exact hcancel u hur

end Opposite

section Period

variable {J G H L : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup L]

/-- Starting from any killing power, take the first one. If it also
killed B, the previous multiple would contradict the kernel condition. -/
private theorem first_period (p : ℕ) (A : H →+ G) (B : H →+ L)
    (hk : ∀ z, p • B z = 0 → A z = 0) (z : H) (hn : A z ≠ 0)
    (r : ℕ) (hr : p ^ r • A z = 0) :
    ∃ n : ℕ, n • A z = 0 ∧ n • B z ≠ 0 := by
  induction r with
  | zero => exact (hn (by simpa only [pow_zero, one_smul] using hr)).elim
  | succ r ih =>
    by_cases he : p ^ r • A z = 0
    · exact ih he
    refine ⟨p ^ (r + 1), hr, fun hkill => he ?_⟩
    rw [← A.map_nsmul]
    apply hk
    rw [B.map_nsmul]
    rwa [pow_succ', mul_smul] at hkill

private theorem all_killed [Fintype J] (p : ℕ) (a : J → ℕ)
    (y : (j : J) → ZMod (p ^ a j)) : p ^ (∑ j, a j) • y = 0 := by
  funext j
  have hd : p ^ a j ∣ p ^ ∑ k, a k :=
    pow_dvd_pow p (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ j))
  change p ^ (∑ k, a k) • y j = 0
  rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul]

/-- Both products use the projections of the actual positions. -/
theorem split_avoiding [Fintype J] (p : ℕ) [Fact p.Prime] (a : J → ℕ)
    (A : H →+ ((j : J) → ZMod (p ^ a j))) (B : H →+ L)
    (hk : ∀ z, p • B z = 0 → A z = 0)
    {N : ℕ} (x : Fin N → H) (hx : ∀ i, A (x i) ≠ 0)
    (hbad : ¬ ∃ S : Finset (Fin N), S.Nonempty ∧
      A (∑ i ∈ S, x i) = 0 ∧ B (∑ i ∈ S, x i) ≠ 0) :
    ∃ T : Finset (Fin N), factors p (fun i => A (x i)) T ≠ 0 ∧
      factors p (fun i => A (x i)) (univ \ T) ≠ 0 := by
  apply split_of_no_coset
  intro ho
  obtain ⟨s, hs, ha, hb⟩ := of_local_periods (fun i => A (x i)) (fun i => B (x i)) ho
    (fun i => first_period p A B hk (x i) (hx i) _ (all_killed p a (A (x i))))
  exact hbad ⟨s, hs, by rwa [map_sum], by rwa [map_sum]⟩

end Period

end TwoTests
