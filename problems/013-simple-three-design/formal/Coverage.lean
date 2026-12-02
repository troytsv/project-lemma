import Prefix
import Mathlib.Tactic

namespace Design16.LeePrefix
open Finset

def incidence (family : Finset Block) (q : Block) : ℕ :=
  (family.filter fun b => q ⊆ b).card

/-- Lower bound on the residual score contributed by a single signed subset. -/
def unitDemand (core : Finset Block) (t : Block × ℤ) : ℤ :=
  let used := incidence core t.1
  let total : ℕ := if t.1.card = 1 then 14 else if t.1.card = 2 then 5 else
                   if 0 ≤ t.2 then max 1 used else 2
  t.2 * ((total : ℤ) - used)

def lowerPrice (core : Finset Block) (ts : List (Block × ℤ)) : ℤ :=
  (ts.map (unitDemand core)).sum

def blockPrice (ts : List (Block × ℤ)) (b : Block) : ℤ :=
  (ts.map fun t => if t.1 ⊆ b then t.2 else 0).sum

theorem incidence_split {core family : Finset Block} (h : core ⊆ family) (q : Block) :
    incidence (family \ core) q + incidence core q = incidence family q := by
  have sub : core.filter (q ⊆ ·) ⊆ family.filter (q ⊆ ·) := filter_subset_filter _ h
  have split : (family \ core).filter (q ⊆ ·) =
      family.filter (q ⊆ ·) \ core.filter (q ⊆ ·) := by ext; simp; tauto
  unfold incidence
  rw [split]
  exact card_sdiff_add_card_eq_card sub

theorem bounded_family {core family : Finset Block} (sub : core ⊆ family)
    (one : ∀ q : Block, q.card = 1 → incidence family q = 14)
    (two : ∀ q : Block, q.card = 2 → incidence family q = 5)
    (three : ∀ q : Block, q.card = 3 → incidence family q = 1 ∨ incidence family q = 2)
    (ts : List (Block × ℤ))
    (sizes : ∀ t ∈ ts, t.1.card = 1 ∨ t.1.card = 2 ∨ t.1.card = 3) :
    lowerPrice core ts ≤ ∑ b ∈ family \ core, blockPrice ts b := by
  induction ts with
  | nil => simp [lowerPrice, blockPrice]
  | cons t ts ih =>
    have sz := sizes t (by simp)
    have tail := ih fun t ht => sizes t (by simp [ht])
    have hs := incidence_split sub t.1
    have bound : unitDemand core t ≤ t.2 * (incidence (family \ core) t.1 : ℤ) := by
      unfold unitDemand
      dsimp only
      rcases sz with s | s | s
      · rw [ite_eq_left s]
        have := one _ s
        have hc : (14 : ℤ) - incidence core t.1 = incidence (family \ core) t.1 := by omega
        exact le_of_eq (congrArg (fun x : ℤ => t.2 * x) hc)
      · rw [ite_eq_right (by omega), ite_eq_left s]
        have := two _ s
        have hc : (5 : ℤ) - incidence core t.1 = incidence (family \ core) t.1 := by omega
        exact le_of_eq (congrArg (fun x : ℤ => t.2 * x) hc)
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have ht := three _ s
        by_cases pos : 0 ≤ t.2
        · rw [ite_eq_left pos]
          apply mul_le_mul_of_nonneg_left _ pos
          omega
        · rw [ite_eq_right pos]
          apply mul_le_mul_of_nonpos_left _ (by omega)
          omega
    have eq : (∑ b ∈ family \ core, if t.1 ⊆ b then t.2 else 0) =
        t.2 * (incidence (family \ core) t.1 : ℤ) := by
      rw [← sum_filter]
      simp [incidence, mul_comm]
    simpa only [lowerPrice, blockPrice, List.map_cons, List.sum_cons, sum_add_distrib, eq]
      using add_le_add bound tail

end Design16.LeePrefix
