module

public import Lemma039.Spill

@[expose] public section

open Finset
namespace LatinGrid
variable {n m s : ℕ} [NeZero m]

theorem locus_step (x : Fin n) (p : Route m) (hmn : m < n) {i j : ZMod m}
    (he : tier p i ≤ tier p j) :
    locus x p i + (↑(tier p j - tier p i : ℕ) : ℚ) ≤ locus x p j := by
  have hu : (m:ℚ) ≤ n - (1:ℚ) := by
    rw [le_sub_iff_add_le]
    exact_mod_cast hmn
  have hp := NeZero.pos m
  have he' : (tier p i : ℚ) ≤ tier p j := by exact_mod_cast he
  rw [locus,locus,Nat.cast_sub he]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr he')]

def shortSide (s : ℕ) (x : Fin n) (p : Route m) (t : Fin n) :=
  univ.filter fun j => locus x p j + 640*s ≤ t.val

def longSide (s : ℕ) (x : Fin n) (p : Route m) (t : Fin n) :=
  univ.filter fun j => (t.val:ℚ) + 640*s ≤ locus x p j

theorem upward_rare (x : Fin n) (p : Route m) (t : Fin n) (hs : 0 < s) (hn : n ≤ s^2)
    (hm : sigma m ≤ 4) (hmn : m < n) :
    odds (fun g => s ≤ ((shortSide s x p t).filter (fun j => t.val ≤ loc x p g j)).card) ≤
      costBit s := by
  let A := shortSide s x p t
  rcases A.eq_empty_or_nonempty with he|ha
  · apply odds_le (bit_pos s).le
    intro g hg
    rw [show shortSide s x p t = ∅ from he,filter_empty,card_empty] at hg
    omega
  obtain ⟨i,hi,hu⟩ := exists_max_image A (tier p) ha
  let d (j : ZMod m) := tier p i - tier p j
  have inj : Set.InjOn d ↑A := by
    intro j hj k hk heq
    have := hu j hj
    have hk' := hu k hk
    apply tier_inj p
    unfold d at heq
    omega
  refine spill_cost x p hs hn hm A d inj (fun g j => t.val ≤ loc x p g j) (Or.inl ?_)
  intro g j hj hg
  have step : locus x p j + (d j:ℚ) ≤ locus x p i := locus_step x p hmn (hu j hj)
  have start : locus x p i + 640*s ≤ (t.val:ℚ) := (mem_filter.mp hi).2
  have hit : (t.val:ℚ) ≤ loc x p g j := by exact_mod_cast hg
  linarith only [step,start,hit]

theorem downward_rare (x : Fin n) (p : Route m) (t : Fin n) (hs : 0 < s) (hn : n ≤ s^2)
    (hm : sigma m ≤ 4) (hmn : m < n) :
    odds (fun g => s ≤ ((longSide s x p t).filter (fun j => loc x p g j ≤ t.val)).card) ≤
      costBit s := by
  let A := longSide s x p t
  rcases A.eq_empty_or_nonempty with he|ha
  · apply odds_le (bit_pos s).le
    intro g hg
    rw [show longSide s x p t = ∅ from he,filter_empty,card_empty] at hg
    omega
  obtain ⟨i,hi,hu⟩ := exists_min_image A (tier p) ha
  let d (j : ZMod m) := tier p j - tier p i
  have inj : Set.InjOn d ↑A := by
    intro j hj k hk heq
    have := hu j hj
    have hk' := hu k hk
    apply tier_inj p
    unfold d at heq
    omega
  refine spill_cost x p hs hn hm A d inj (fun g j => loc x p g j ≤ t.val) (Or.inr ?_)
  intro g j hj hg
  have step : locus x p i + (d j:ℚ) ≤ locus x p j := locus_step x p hmn (hu j hj)
  have start : (t.val:ℚ) + 640*s ≤ locus x p i := (mem_filter.mp hi).2
  have hit : (loc x p g j:ℚ) ≤ t.val := by exact_mod_cast hg
  linarith only [step,start,hit]

end LatinGrid
