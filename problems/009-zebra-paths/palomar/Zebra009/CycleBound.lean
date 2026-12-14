module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace Zebra

variable {V : Type*} {c m : ℕ}

def edgeScore (y : V → ℤ) (z : Fin c → ℕ) (cuts : Fin c → V → Bool)
    (a b : V) : ℤ :=
  y a + y b + ∑ k, if cuts k a ≠ cuts k b then (z k : ℤ) else 0

def capacity [Fintype V] (adj : V → V → Prop) [DecidableRel adj]
    (y : V → ℤ) (z : Fin c → ℕ) (cuts : Fin c → V → Bool) : ℤ :=
  ∑ a, ∑ b, if adj a b then max 0 (edgeScore y z cuts a b) else 0

private theorem sum_two_le {α : Type*} [Fintype α] (g : α → ℤ)
    (hg : ∀ a, 0 ≤ g a) {a b : α} (hab : a ≠ b) :
    g a + g b ≤ ∑ i, g i := by
  classical
  calc
    g a + g b = ∑ i ∈ ({a, b} : Finset α), g i := by simp [hab]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by aesop)

private theorem cyclic_const [NeZero m] (b : ZMod m → Bool) (v : Bool)
    (hnext : ∀ i, b i = v → b (i + 1) = v) (a : ZMod m) (ha : b a = v) :
    ∀ j, b j = v := by
  have hnat (n : ℕ) : b (a + n) = v := by
    induction n with
    | zero => simpa using ha
    | succ n ih => simpa [Nat.cast_succ, add_assoc] using hnext (a + n) ih
  intro j
  simpa using hnat (j - a).val

private theorem crossings [NeZero m] (b : ZMod m → Bool) (z : ℕ)
    (h : ∃ i j, b i ≠ b j) :
    2 * (z : ℤ) ≤ ∑ i, if b i ≠ b (i + 1) then (z : ℤ) else 0 := by
  obtain ⟨a, d, had⟩ := h
  have hex (v : Bool) : ∃ i, b i = v ∧ b (i + 1) ≠ v := by
    by_contra! hn
    by_cases ha : b a = v
    · exact had (ha.trans (cyclic_const b v hn a ha d).symm)
    · have hd : b d = v := by cases v <;> cases ha' : b a <;> cases hd' : b d <;> simp_all
      exact had ((cyclic_const b v hn d hd a).trans hd.symm)
  obtain ⟨i, hi, hi'⟩ := hex false
  obtain ⟨j, hj, hj'⟩ := hex true
  have hij : i ≠ j := by intro hij; simp [hij, hj] at hi
  have hi'' : b i ≠ b (i + 1) := fun he => hi' (he.symm.trans hi)
  have hj'' : b j ≠ b (j + 1) := fun he => hj' (he.symm.trans hj)
  have hsum := sum_two_le (fun i => if b i ≠ b (i + 1) then (z : ℤ) else 0)
    (by intro i; split <;> omega) hij
  simpa only [ite_eq_left hi'', ite_eq_left hj'', two_mul] using hsum

private theorem sum_add_one [NeZero m] (g : ZMod m → ℤ) :
    (∑ i, g (i + 1)) = ∑ i, g i := by
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) g

theorem cycle_bound [NeZero m] [Fintype V] (hm : 3 ≤ m)
    (adj : V → V → Prop) [DecidableRel adj] (hsym : ∀ ⦃a b⦄, adj a b → adj b a)
    (y : V → ℤ) (z : Fin c → ℕ) (cuts : Fin c → V → Bool)
    (f : ZMod m → V) (hf : Function.Injective f) (hadj : ∀ i, adj (f i) (f (i + 1)))
    (hcuts : ∀ k, ∃ i j, cuts k (f i) ≠ cuts k (f j)) :
    2 * (2 * (∑ i, y (f i)) + 2 * (∑ k, (z k : ℤ))) ≤ capacity adj y z cuts := by
  classical
  let e := edgeScore y z cuts
  have he (a b : V) : e a b = e b a := by
    simp only [e, edgeScore, add_comm (y a) (y b)]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : cuts k a = cuts k b
    · simp [hk]
    · simp [hk, Ne.symm hk]
  have hdeg : 2 * (∑ i, y (f i)) + 2 * (∑ k, (z k : ℤ)) ≤
      ∑ i, e (f i) (f (i + 1)) := by
    have h : (∑ k : Fin c, 2 * (z k : ℤ)) ≤
        ∑ k : Fin c, ∑ i : ZMod m,
          if cuts k (f i) ≠ cuts k (f (i+1)) then (z k : ℤ) else 0 :=
      Finset.sum_le_sum (fun k _ => crossings (fun i => cuts k (f i)) (z k) (hcuts k))
    rw [← Finset.mul_sum, Finset.sum_comm] at h
    simp only [e, edgeScore, Finset.sum_add_distrib]
    have hshift := sum_add_one (y ∘ f)
    change (∑ i, y (f (i + 1))) = ∑ i, y (f i) at hshift
    rw [hshift]
    omega
  let g := fun a b => if adj a b then max 0 (e a b) else 0
  have hg (a b : V) : 0 ≤ g a b := by
    dsimp [g]
    split
    · exact le_max_left _ _
    · exact le_rfl
  have htwo : (2 : ZMod m) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    have hcast : (2 : ZMod m).val = 2 := by
      simpa only [Nat.cast_ofNat] using ZMod.val_natCast_of_lt (show 2 < m by omega)
    change (2 : ZMod m).val = (0 : ZMod m).val at hv
    rw [hcast, ZMod.val_zero] at hv
    omega
  have hpair (i : ZMod m) :
      e (f i) (f (i + 1)) + e (f (i - 1)) (f i) ≤ ∑ b, g (f i) b := by
    have hne : f (i + 1) ≠ f (i - 1) := by
      intro h
      have hj := hf h
      apply htwo
      linear_combination hj
    have hp : (i - 1) + 1 = i := sub_add_cancel _ _
    have hprev := hadj (i - 1)
    rw [hp] at hprev
    calc
      _ ≤ g (f i) (f (i + 1)) + g (f i) (f (i - 1)) := by
        apply add_le_add
        · simp [g, hadj i]
        · rw [he (f (i - 1)) (f i)]
          simp [g, hsym hprev]
      _ ≤ _ := sum_two_le (g (f i)) (hg _) hne
  have hshift := sum_add_one (fun i => e (f (i - 1)) (f i))
  simp only [add_sub_cancel_right] at hshift
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpair i)
  rw [Finset.sum_add_distrib, ← hshift] at hs
  have hrange : (∑ i : ZMod m, ∑ b, g (f i) b) ≤ ∑ a, ∑ b, g a b := by
    rw [← Finset.sum_image (f := fun a => ∑ b, g a b) (fun _ _ _ _ h => hf h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro a _ _
      exact Finset.sum_nonneg (fun b _ => hg a b))
  change _ ≤ ∑ a, ∑ b, g a b
  linarith [hs.trans hrange]

end Zebra
