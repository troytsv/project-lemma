module

public import Lemma039.FoldLaw
public import Lemma039.Angles

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinDisc

private def stripHit (u t : ℝ) : ℝ := if |t| ≤ u then 1 else 0

private theorem stripHit_nonneg (u t : ℝ) : 0 ≤ stripHit u t := by
  unfold stripHit
  split <;> norm_num

private theorem stripHit_neg (u t : ℝ) : stripHit u (-t) = stripHit u t := by
  simp only [stripHit, abs_neg]

/- On a single lift the two slopes give two possible ordinary intervals.
   Retaining both at the half-turn can only increase the count. -/
private def stripLift (u x y a : ℝ) : ℝ :=
  stripHit u (2*a - (y - 2*x)) + stripHit u (2*a - (2 - y - 2*x))

private theorem stripLift_nonneg (u x y a : ℝ) : 0 ≤ stripLift u x y a :=
  add_nonneg (stripHit_nonneg _ _) (stripHit_nonneg _ _)

private theorem strip_on_lift (u x y a : ℝ) (h : 0 ≤ a+x ∧ a+x < 1) :
    stripHit u (folded (a+x) - y) ≤ stripLift u x y a := by
  rw [folded, Int.fract_eq_self.mpr h, stripLift]
  rcases le_total (a+x) (1-(a+x)) with hl | hr
  · rw [min_eq_left hl, show 2*(a+x) - y = 2*a - (y - 2*x) by ring]
    exact le_add_of_nonneg_right (stripHit_nonneg _ _)
  · rw [min_eq_right hr, show 2*(1-(a+x)) - y = -(2*a - (2-y-2*x)) by ring,
      stripHit_neg]
    exact le_add_of_nonneg_left (stripHit_nonneg _ _)

private theorem strip_two_lifts (u x y a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) :
    stripHit u (folded (a+x) - y) ≤
      stripLift u (Int.fract x) y a + stripLift u (Int.fract x - 1) y a := by
  have e : a + x = a + Int.fract x + (⌊x⌋ : ℝ) := by
    rw [add_assoc, Int.fract_add_floor]
  rw [e, folded_add_int]
  rcases lt_or_ge (a + Int.fract x) 1 with h | h
  · exact (strip_on_lift u (Int.fract x) y a ⟨add_nonneg ha (Int.fract_nonneg x), h⟩).trans
      (le_add_of_nonneg_right (stripLift_nonneg _ _ _ _))
  · have e' : a + Int.fract x = a + (Int.fract x - 1) + ((1 : ℤ) : ℝ) := by
      rw [Int.cast_one]
      ring
    rw [e', folded_add_int]
    have hr : 0 ≤ a + (Int.fract x - 1) ∧ a + (Int.fract x - 1) < 1 := by
      constructor <;> linarith only [h, ha', Int.fract_lt_one x]
    exact (strip_on_lift u (Int.fract x - 1) y a hr).trans
      (le_add_of_nonneg_left (stripLift_nonneg _ _ _ _))

variable {p : ℕ} [Fact p.Prime]

/- The extreme representatives of a nonempty closed interval differ by
   at most p*u. The extra point accounts for both endpoints. -/
private theorem strip_interval (z : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (∑ s : ZMod p, stripHit u (2*arg s - z)) ≤ (p : ℝ)*u + 1 := by
  let S := univ.filter fun s : ZMod p => |2*arg s - z| ≤ u
  have eq : (∑ s : ZMod p, stripHit u (2*arg s - z)) = (S.card : ℝ) :=
    sum_boole (R := ℝ) (fun s : ZMod p => |2*arg s - z| ≤ u) univ
  rw [eq]
  rcases S.eq_empty_or_nonempty with he | hs
  · rw [he, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨a, ha, hmin⟩ := exists_min_image S ZMod.val hs
  obtain ⟨b, hb, hmax⟩ := exists_max_image S ZMod.val hs
  have hc : S.card ≤ b.val + 1 - a.val := by
    rw [← Nat.card_Ico]
    refine card_le_card_of_injOn ZMod.val ?_ (ZMod.val_injective p).injOn
    intro s hs'
    exact mem_Ico.mpr ⟨hmin s hs', Nat.lt_succ_of_le (hmax s hs')⟩
  have hspan : arg b - arg a ≤ u := by
    have ha' : |2*arg a - z| ≤ u := (mem_filter.mp ha).2
    have hb' : |2*arg b - z| ≤ u := (mem_filter.mp hb).2
    linarith only [(abs_le.mp ha').1, (abs_le.mp hb').2]
  unfold arg at hspan
  rw [← sub_div] at hspan
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  calc
    _ ≤ ((b.val + 1 - a.val : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ _ := by
      rw [Nat.cast_sub ((hmin b hb).trans (Nat.le_succ _)), Nat.cast_succ]
      linarith only [(div_le_iff₀ hp).mp hspan]

private theorem strip_lift_bound (x y : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (∑ s : ZMod p, stripLift u x y (arg s)) ≤ 2*((p : ℝ)*u + 1) := by
  unfold stripLift
  rw [sum_add_distrib, two_mul ((p : ℝ)*u + 1)]
  exact add_le_add (strip_interval (p := p) (y - 2*x) hu)
    (strip_interval (p := p) (2 - y - 2*x) hu)

theorem strip_count (x y : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (∑ s : ZMod p, if |folded (arg s + x) - y| ≤ u then (1 : ℝ) else 0) ≤
      4*((p : ℝ)*u + 1) := by
  calc
    _ ≤ ∑ s : ZMod p, (stripLift u (Int.fract x) y (arg s) +
        stripLift u (Int.fract x - 1) y (arg s)) := by
      refine sum_le_sum fun s _ => ?_
      have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have h₀ : 0 ≤ arg s := by unfold arg; positivity
      have h₁ : arg s < 1 := by
        rw [arg, div_lt_iff₀ hp, one_mul]
        exact_mod_cast ZMod.val_lt s
      exact strip_two_lifts u x y (arg s) h₀ h₁
    _ ≤ 2*((p : ℝ)*u + 1) + 2*((p : ℝ)*u + 1) := by
      rw [sum_add_distrib]
      exact add_le_add (strip_lift_bound (p := p) (Int.fract x) y hu)
        (strip_lift_bound (p := p) (Int.fract x - 1) y hu)
    _ = _ := by ring

end LatinDisc
end
