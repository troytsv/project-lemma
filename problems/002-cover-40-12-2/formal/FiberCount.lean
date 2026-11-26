import Mathlib.Tactic

/-! An exact ordered-twin bound for eighteen points with small fibers. -/
namespace CoverForty.FiberCount

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def fiber (H : Finset α) (f : α → β) (x : α) : Finset α :=
  H.filter fun y => f y = f x

def orderedTwins (H : Finset α) (f : α → β) : ℕ :=
  ∑ x ∈ H, ((fiber H f x).erase x).card

theorem orderedTwins_eq_fifty {H : Finset α} (f : α → β)
    (hH : H.card = 18)
    (cap : ∀ x ∈ H, (fiber H f x).card ≤ 5)
    (large : (H.filter fun x => 4 ≤ (fiber H f x).card).card ≤ 9)
    (lower : 50 ≤ orderedTwins H f) :
    orderedTwins H f = 50 ∧ ∀ x ∈ H, ∃ y ∈ H, y ≠ x ∧ f y = f x := by
  let big (x : α) := 4 ≤ (fiber H f x).card
  let full (x : α) := (fiber H f x).card = 5
  let score (x : α) : ℕ := 2 + (if big x then 1 else 0) + (if full x then 1 else 0)
  change (H.filter big).card ≤ 9 at large
  have fullCard : (H.filter full).card ≤ 5 := by
    by_cases h : (H.filter full).Nonempty
    · obtain ⟨x, hx⟩ := h
      have hx5 : (fiber H f x).card = 5 := (mem_filter.mp hx).2
      have sub : H.filter full ⊆ fiber H f x := by
        intro y hy
        obtain ⟨hyH, hy5⟩ := mem_filter.mp hy
        by_contra out
        have ne : f y ≠ f x := fun eq => out (mem_filter.mpr ⟨hyH, eq⟩)
        have dis : Disjoint (fiber H f x) (fiber H f y) := by
          refine disjoint_left.mpr ?_
          intro z zx zy
          exact ne ((mem_filter.mp zy).2.symm.trans (mem_filter.mp zx).2)
        have subLarge : fiber H f x ∪ fiber H f y ⊆ H.filter big := by
          intro z hz
          have memBig (w : α) (hw : (fiber H f w).card = 5)
              (hzw : z ∈ fiber H f w) : z ∈ H.filter big := by
            obtain ⟨hzH, hzEq⟩ := mem_filter.mp hzw
            have same : fiber H f z = fiber H f w := by simp [fiber, hzEq]
            exact mem_filter.mpr ⟨hzH, by simp [big, same, hw]⟩
          exact (mem_union.mp hz).elim (memBig x hx5) (memBig y hy5)
        have ht := card_le_card subLarge
        rw [card_union_of_disjoint dis, hx5, show (fiber H f y).card = 5 from hy5] at ht
        exact (by omega : False)
      simpa [hx5] using card_le_card sub
    · simp [not_nonempty_iff_eq_empty.mp h]
  have scoreBound : ∑ x ∈ H, score x ≤ 50 := by
    simp only [score, sum_add_distrib, sum_const, Nat.nsmul_eq_mul, sum_boole]
    change H.card * 2 + (H.filter big).card + (H.filter full).card ≤ 50
    omega
  have pointBound (x : α) (hx : x ∈ H) : ((fiber H f x).erase x).card ≤ score x := by
    have memFiber : x ∈ fiber H f x := mem_filter.mpr ⟨hx, rfl⟩
    rw [card_erase_of_mem memFiber]
    have hc := cap x hx
    unfold score
    split <;> split <;> simp only [big, full] at * <;> omega
  have upper : orderedTwins H f ≤ 50 :=
    (sum_le_sum pointBound).trans scoreBound
  refine ⟨le_antisymm upper lower, ?_⟩
  intro x hx
  by_contra noTwin
  have empty : (fiber H f x).erase x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hne, hy⟩ := mem_erase.mp hy
    obtain ⟨hyH, heq⟩ := mem_filter.mp hy
    exact noTwin ⟨y, hyH, hne, heq⟩
  have strict : orderedTwins H f < ∑ y ∈ H, score y := by
    apply sum_lt_sum pointBound
    exact ⟨x, hx, by simp only [empty, card_empty, score]; omega⟩
  omega

end CoverForty.FiberCount
