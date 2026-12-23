module

public import Lemma031.Shape78
public import Lemma031.Final
public import Lemma031.Blocks
public import Lemma031.Patterns78
public import Lemma031.Rank15

@[expose] public section

open Finset
namespace Stars15.Small

open Envelope Envelope.Boundary Inverse

theorem at_most_nine {s : Family} {w : Edge → ℕ} {v k : ℕ}
    (h : Physical s w v k) (pos : 0 < k) (big : 87*k ≤ 26*v) :
    (Original.fours s).card ≤ 9 := by
  have scale : (∑ p ∈ s, (w p : ℝ)) = (v:ℝ) := by rw [← Nat.cast_sum,h.mass]
  have size : 87 * (k:ℝ) ≤ 26 * (∑ p ∈ s, (w p : ℝ)) := by
    rw [scale]; exact_mod_cast big
  have cap (i : Site) : load s (fun p => (w p : ℝ)) i ≤ (k:ℝ) := by
    rw [load,← Nat.cast_sum]
    exact_mod_cast h.cap i
  obtain ⟨_,G,_,_,_,_,gc,_,_,_,_,recover⟩ :=
    shape s _ _ (by exact_mod_cast pos) (fun p _ => Nat.cast_nonneg _)
      (fun p hp _ q hq _ => h.hit p hp q hq) cap size
  have sub : Original.fours s ⊆ G := by
    intro p hp
    obtain ⟨ps,c⟩ := mem_filter.mp hp
    exact recover p c (fun q hq _ => h.hit p ps q hq)
  exact (card_le_card sub).trans gc.le

theorem integer_bound {k v : ℕ} (pos : 0 < k) (big : 87*k ≤ 26*v) (fit : Fits 15 v k) :
    v ≤ target k := by
  obtain ⟨B,cap,cover⟩ := fit
  have h := count B (by omega) cap cover
  have few := at_most_nine h pos big
  have big' : 3*k < v := by omega
  have rank := rank_round _ _ k h.hit h.cap few (by rw [h.mass];exact big')
  rw [h.mass] at rank
  have le : v ≤ 4*k := by
    by_contra! high
    rw [Nat.sub_eq_zero_of_le high.le] at rank
    omega
  exact rank_to_target k v le rank

theorem exclude57 :
    ¬ ∃ B : Fin 15 → Finset (Fin 57), (∀ i, (B i).card ≤ 17) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i := by
  intro h
  exact (by decide : ¬ 57 ≤ target 17) (integer_bound (by decide) (by decide) h)

theorem exclude87 :
    ¬ ∃ B : Fin 15 → Finset (Fin 87), (∀ i, (B i).card ≤ 26) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i := by
  rintro ⟨B,cap,cover⟩
  have h := count B (by decide) cap cover
  exact Nat.not_succ_le_self _ ((ten87 h).trans (at_most_nine h (by decide) (by decide)))

end Stars15.Small
