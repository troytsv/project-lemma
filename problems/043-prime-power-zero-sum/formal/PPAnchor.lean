import PPBound
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-!
Two distinct maximal choices. The first fixes the coefficient at the identity.
The second allows an arbitrary surviving coefficient on the unused indices.
All sets here are sets of positions.
-/

noncomputable section

namespace PrimePowerSum

open Finset

variable {G ι : Type*} [AddCommGroup G] [DecidableEq ι]

def tally (p : ℕ) (b : ι → G) (s : Finset ι) (x : G) : ZMod p :=
  (factors p b s).coeff x

theorem tally_insert (p : ℕ) (b : ι → G) {i : ι} {s : Finset ι} (hi : i ∉ s) (x : G) :
    tally p b (insert i s) x = tally p b s (x - b i) - tally p b s x := by
  unfold tally
  rw [factors_insert p b hi, mul_comm (diff p (b i)), diff, mul_sub, mul_one,
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, mono,
      AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_eq_add_neg x]

theorem realized (p : ℕ) (b : ι → G) (s : Finset ι) (x : G)
    (h : tally p b s x ≠ 0) :
    ∃ u ⊆ s, ∑ j ∈ u, b j = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    refine ⟨∅, Subset.rfl, ?_⟩
    rw [sum_empty]
    by_contra hne
    exact h (by simp [tally, factors, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, Ne.symm hne])
  | @insert i s hi ih =>
    by_cases h0 : tally p b s x = 0
    · rw [tally_insert p b hi, h0, sub_zero] at h
      obtain ⟨u, hu, he⟩ := ih (x - b i) h
      refine ⟨insert i u, insert_subset_insert i hu, ?_⟩
      rw [sum_insert (fun hmem => hi (hu hmem)), he, add_comm, sub_add_cancel]
    · obtain ⟨u, hu, he⟩ := ih x h0
      exact ⟨u, hu.trans (subset_insert i s), he⟩

/-- Larger products have zero identity coefficient. This applies even after
adding more than one unused index, which is essential for this induction. -/
theorem shift_identity (p : ℕ) (b : ι → G) (t u : Finset ι)
    (hd : Disjoint t u)
    (hmax : ∀ v : Finset ι, t.card < v.card → tally p b v 0 = 0) :
    tally p b t (-(∑ j ∈ u, b j)) = tally p b t 0 := by
  induction u using Finset.induction_on generalizing t with
  | empty => simp
  | @insert i u hi ih =>
    obtain ⟨hit, htu⟩ := disjoint_insert_right.mp hd
    have hlt : t.card < (insert i t).card := by
      rw [card_insert_of_notMem hit]
      exact Nat.lt_succ_self _
    have hbig := ih (insert i t) (disjoint_insert_left.mpr ⟨hi, htu⟩)
      (fun v hv => hmax v (lt_trans hlt hv))
    rw [tally_insert p b hit, hmax _ hlt] at hbig
    rw [sum_insert hi, neg_add_rev, ← sub_eq_add_neg]
    exact (sub_eq_zero.mp hbig).trans (ih t htu hmax)

variable [Fintype ι]

/-- One set cancels every subset of its complement. The same cancelling
subset can be used for any two representations of the same sum. -/
theorem anchor (p : ℕ) [Fact p.Prime] (b : ι → G) :
    ∃ t : Finset ι, tally p b t 0 ≠ 0 ∧
       ∀ u ⊆ univ \ t, ∃ v ⊆ t, ∑ j ∈ v, b j = -(∑ j ∈ u, b j) := by
  classical
  let choices := (univ : Finset ι).powerset.filter (fun t => tally p b t 0 ≠ 0)
  have h0 : tally p b ∅ 0 ≠ 0 := by simp [tally, factors]
  have he : choices.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), h0⟩⟩
  obtain ⟨t, ht, hupper⟩ := choices.exists_max_image Finset.card he
  have ht0 := (mem_filter.mp ht).2
  have hmax : ∀ v : Finset ι, t.card < v.card → tally p b v 0 = 0 := by
    intro v hv
    by_contra hne
    exact hv.not_ge (hupper v (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hne⟩))
  refine ⟨t, ht0, ?_⟩
  intro u hu
  have hd : Disjoint t u := disjoint_left.mpr fun _ hj hk => (mem_sdiff.mp (hu hk)).2 hj
  exact realized p b t _ (by rwa [shift_identity p b t u hd hmax])

/-- The coset hypothesis in Li, Ling, Sun and Zhu, Lemma 3.2(i).
The position i is separate from both representing sets. -/
def Opposite (b : ι → G) : Prop :=
  ∃ (i : ι) (t : Finset ι) (x : G), i ∉ t ∧ ∀ k : ℕ,
    (∃ u ⊆ (univ \ t).erase i, ∑ j ∈ u, b j = x + k • b i) ∧
    (∃ v ⊆ t, ∑ j ∈ v, b j = -(x + k • b i))

theorem opposite_of_bound (p : ℕ) [Fact p.Prime] (b : ι → G) (d : ℕ)
    (hb : ∀ (s : Finset ι) (x : G), tally p b s x ≠ 0 → s.card ≤ d)
    (hlen : 2 * d < Fintype.card ι) : Opposite b := by
  classical
  obtain ⟨t, ht, hcancel⟩ := anchor p b
  let R := univ \ t
  have hR : d < R.card := by
    have h := card_sdiff_add_card_eq_card (subset_univ t)
    rw [card_univ] at h
    have ht' := hb t 0 ht
    dsimp only [R]
    omega
  let choices := R.powerset.filter (fun a => ∃ x, tally p b a x ≠ 0)
  have he : choices.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), 0, ?_⟩⟩
    simp [tally, factors]
  obtain ⟨a, ha, hupper⟩ := choices.exists_max_image Finset.card he
  obtain ⟨haR, x, hx⟩ := mem_filter.mp ha
  have has := mem_powerset.mp haR
  obtain ⟨i, hiR, hi⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt (hb a x hx) hR)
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

theorem prime_power_coset {r n a p : ℕ} [Fact p.Prime] (hn : n = p ^ a) (hr : 0 < r)
    (b : ι → Vec r n) (hlen : 2 * (r * (n - 1)) < Fintype.card ι) : Opposite b := by
  refine opposite_of_bound p b _ ?_ hlen
  intro s x h
  apply length_of_nonzero hn hr b s
  intro hzero
  exact h (by simp [tally, hzero])

end PrimePowerSum
