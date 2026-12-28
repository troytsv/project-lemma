module

public import Lemma039.LatinDiscCount
public import Lemma039.LatinDiscWinding

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinStrict

def cover (p : ℕ) [Fact p.Prime] (x : ℝ) (A : Finset ℝ) (u : ℝ) : Finset (ZMod p) := by
  classical
  exact univ.filter fun s => ∃ a ∈ A, |score x s - a| ≤ u

/-- A short forward shift costs at most twice its length, even across the seam. -/
private theorem forward_score {p : ℕ} [Fact p.Prime] (x : ℝ) (s t : ZMod p) :
    |score x (s+t) - score x s| ≤ 2 * arg t := by
  have e := ((arg_add s t).add (Period.refl x)).folded_eq
  rw [score, score, ← e, add_right_comm (arg s) (arg t) x]
  apply (LatinDisc.folded_lip _ _).trans_eq
  rw [add_sub_cancel_left, abs_of_nonneg (show 0 ≤ arg t by unfold arg; positivity)]

/-- Use precisely the representatives in [0,p*u). If too few are present,
    all natural numbers from zero through the cardinality would embed in W. -/
theorem widen (p : ℕ) [Fact p.Prime] (x : ℝ) (A : Finset ℝ) {u : ℝ}
    (_h : 0 < u) (hu : u ≤ 1) :
    ∃ W : Finset (ZMod p), (p:ℝ)*u ≤ W.card ∧
      ∀ s ∈ cover p x A u, ∀ t ∈ W, s+t ∈ cover p x A (3*u) := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let W := univ.filter fun t : ZMod p => (t.val:ℝ) < (p:ℝ)*u
  refine ⟨W, ?_, ?_⟩
  · by_contra! hs
    have hbound : (p:ℝ)*u ≤ p := mul_le_of_le_one_right hp.le hu
    have hc : W.card < p := by exact_mod_cast hs.trans_le hbound
    have hit (i : ℕ) (hi : i ∈ range (W.card+1)) : i ≤ W.card :=
      Nat.le_of_lt_succ (mem_range.mp hi)
    have hin : (range (W.card+1)).card ≤ W.card := by
      refine card_le_card_of_injOn (fun i : ℕ => (i : ZMod p)) ?_ ?_
      · intro i hi
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [ZMod.val_natCast_of_lt ((hit i hi).trans_lt hc)]
        have hi' : (i:ℝ) ≤ W.card := by exact_mod_cast hit i hi
        exact hi'.trans_lt hs
      · intro i hi j hj hij
        simpa only [ZMod.val_natCast_of_lt ((hit i hi).trans_lt hc),
          ZMod.val_natCast_of_lt ((hit j hj).trans_lt hc)] using congrArg ZMod.val hij
    rw [card_range] at hin
    omega
  · intro s hs t ht
    unfold cover at hs ⊢
    obtain ⟨a, ha, hs'⟩ := (mem_filter.mp hs).2
    refine mem_filter.mpr ⟨mem_univ _, a, ha, ?_⟩
    have ht' : (t.val:ℝ) < (p:ℝ)*u := (mem_filter.mp ht).2
    have small : arg t < u := by
      rw [arg, div_lt_iff₀ hp, mul_comm u]
      exact ht'
    refine (abs_sub_le _ (score x s) _).trans ?_
    linarith only [forward_score x s t, hs', small]

end LatinStrict
end
