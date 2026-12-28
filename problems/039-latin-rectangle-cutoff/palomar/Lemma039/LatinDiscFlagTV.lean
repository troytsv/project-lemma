module

public import Lemma039.Angles
public import Mathlib.Data.Finset.Max

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinDisc

variable {p : ℕ} [Fact p.Prime]

-- A descent of the indicator can occur only at its last occupied residue.
-- The signed differences sum to zero around the cycle.
private theorem ordered_flag_tv (P : ZMod p → Prop) [DecidablePred P]
    (inside : ∀ s t a : ZMod p, s.val ≤ t.val → t.val ≤ a.val → P s → P a → P t) :
    (∑ s : ZMod p, |(if P (s+1) then (1:ℝ) else 0) -
                    (if P s then (1:ℝ) else 0)|) ≤ 2 := by
  by_cases h : (univ.filter P).Nonempty
  · obtain ⟨a,ha,hmax⟩ := exists_max_image (univ.filter P) ZMod.val h
    let f (s : ZMod p) : ℝ := if P s then 1 else 0
    have balance : (∑ s : ZMod p, f (s+1)) = ∑ s : ZMod p, f s :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) f
    have last (s : ZMod p) (hs : P s) (ht : ¬P (s+1)) : s = a := by
      by_contra hne
      have hle := hmax s (mem_filter.mpr ⟨mem_univ s,hs⟩)
      have hsa : s.val+1 ≤ a.val :=
        Nat.succ_le_of_lt (lt_of_le_of_ne hle (fun e => hne (ZMod.val_injective p e)))
      have step : (s+1).val = s.val+1 := by
        have e : ((s.val+1 : ℕ) : ZMod p) = s+1 := by
          rw [Nat.cast_succ, ZMod.natCast_zmod_val]
        rw [← e, ZMod.val_natCast_of_lt (lt_of_le_of_lt hsa (ZMod.val_lt a))]
      apply ht
      refine inside s (s+1) a ?_ ?_ hs (mem_filter.mp ha).2
      · rw [step]
        exact Nat.le_succ _
      · rw [step]
        exact hsa
    calc
      _ ≤ ∑ s : ZMod p, (f (s+1) - f s + if s = a then (2:ℝ) else 0) := by
        apply sum_le_sum
        intro s _
        change |f (s+1) - f s| ≤ _
        have hn : 0 ≤ (if s = a then (2:ℝ) else 0) := by split <;> norm_num
        by_cases hs : P s
        · have fs : f s = 1 := ite_eq_left hs
          by_cases ht : P (s+1)
          · have ft : f (s+1) = 1 := ite_eq_left ht
            rw [fs, ft, sub_self, abs_zero, zero_add]
            exact hn
          · have ft : f (s+1) = 0 := ite_eq_right ht
            rw [fs, ft, ite_eq_left (last s hs ht)]
            norm_num
        · have fs : f s = 0 := ite_eq_right hs
          have ft : 0 ≤ f (s+1) := by
            dsimp only [f]
            split <;> norm_num
          rw [fs, sub_zero, abs_of_nonneg ft]
          exact le_add_of_nonneg_right hn
      _ = 2 := by
        rw [sum_add_distrib, sum_sub_distrib, balance, sub_self, zero_add]
        simp
  · have empty (s : ZMod p) : ¬P s := fun hs => h ⟨s,mem_filter.mpr ⟨mem_univ s,hs⟩⟩
    norm_num [empty]

theorem suffix_tv (k : ℕ) :
    (∑ s : ZMod p, |(if k ≤ (s+1).val then (1:ℝ) else 0) -
                    (if k ≤ s.val then (1:ℝ) else 0)|) ≤ 2 := by
  exact ordered_flag_tv (fun s : ZMod p => k ≤ s.val)
    (fun _ _ _ h _ hs _ => hs.trans h)

theorem wrap_tv (u v x : ℝ) :
    (∑ s : ZMod p, |(if u < Int.fract (arg (s+1)+x) ∧ Int.fract (arg (s+1)+x) < v
                      then (1:ℝ) else 0) -
                    (if u < Int.fract (arg s+x) ∧ Int.fract (arg s+x) < v
                      then (1:ℝ) else 0)|) ≤ 4 := by
  let z (s : ZMod p) := arg s + Int.fract x
  let g (s : ZMod p) := if z s < 1 ∧ u < z s ∧ z s < v then (1:ℝ) else 0
  let h (s : ZMod p) := if 1 ≤ z s ∧ u < z s-1 ∧ z s-1 < v then (1:ℝ) else 0
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have mono (s t : ZMod p) (hst : s.val ≤ t.val) : z s ≤ z t := by
    dsimp only [z, arg]
    exact add_le_add (div_le_div_of_nonneg_right (by exact_mod_cast hst) hp.le) le_rfl
  have hg : (∑ s : ZMod p, |g (s+1) - g s|) ≤ 2 := by
    refine ordered_flag_tv (fun s : ZMod p => z s < 1 ∧ u < z s ∧ z s < v) ?_
    intro s t a hst hta hs ha
    exact ⟨(mono t a hta).trans_lt ha.1, hs.2.1.trans_le (mono s t hst),
      (mono t a hta).trans_lt ha.2.2⟩
  have hh : (∑ s : ZMod p, |h (s+1) - h s|) ≤ 2 := by
    refine ordered_flag_tv (fun s : ZMod p => 1 ≤ z s ∧ u < z s-1 ∧ z s-1 < v) ?_
    intro s t a hst hta hs ha
    exact ⟨hs.1.trans (mono s t hst), hs.2.1.trans_le (sub_le_sub (mono s t hst) (le_refl 1)),
      (sub_le_sub (mono t a hta) (le_refl 1)).trans_lt ha.2.2⟩
  have pieces (s : ZMod p) :
      (if u < Int.fract (arg s+x) ∧ Int.fract (arg s+x) < v then (1:ℝ) else 0)
      = g s + h s := by
    have shift : arg s + x = z s + ⌊x⌋ := by
      dsimp only [z]
      rw [add_assoc, Int.fract_add_floor]
    dsimp only [g, h]
    rw [shift, Int.fract_add_intCast]
    rcases lt_or_ge (z s) 1 with hs|hs
    · have hz : 0 ≤ z s :=
        add_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le) (Int.fract_nonneg x)
      rw [Int.fract_eq_self.mpr ⟨hz,hs⟩]
      simp [hs, not_le.mpr hs]
    · have ha : arg s < 1 := (div_lt_one hp).mpr (by exact_mod_cast ZMod.val_lt s)
      have ht : z s - 1 < 1 := by
        dsimp only [z]
        linarith only [ha, Int.fract_lt_one x]
      have hz : Int.fract (z s) = z s - 1 := by
        calc
          _ = Int.fract (z s - 1 + ((1:ℤ):ℝ)) := by rw [Int.cast_one, sub_add_cancel]
          _ = _ := by rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨sub_nonneg.mpr hs,ht⟩]
      rw [hz]
      simp [hs, not_lt.mpr hs]
  calc
    _ ≤ ∑ s : ZMod p, (|g (s+1) - g s| + |h (s+1) - h s|) := by
      apply sum_le_sum
      intro s _
      rw [pieces (s+1), pieces s, add_sub_add_comm]
      exact abs_add_le _ _
    _ ≤ 4 := by
      rw [sum_add_distrib]
      linarith only [hg, hh]

end LatinDisc
end
