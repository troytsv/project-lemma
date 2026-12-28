module

public import Lemma040.EPBudget
public import Lemma040.EPContact

@[expose] public section

namespace Capacity16.Pencil8
open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2200

variable {k v : Nat} {A : Family} {w : Mask → Nat} {S : Mask}

variable {O E : Finset Nat}

private def addition (r : Nat) (T : Mask) (m : Nat) :=
  if T.card = 4 then (if r = 3 then 2*(if (T ∩ ninth).Nonempty then 0 else m) else 0) else 0

private theorem sum_added (A : Family) (w : Mask → Nat) (r : Nat) :
    (∑ T ∈ A, addition r T (w T)) = if r = 3 then 2*missed A w else 0 := by
  unfold addition
  rw [← sum_filter]
  by_cases eq : r = 3
  · simp only [ite_eq_left eq,← mul_sum,missed,Weighted.fours]
  simp only [ite_eq_right eq,sum_const_zero]

private theorem point_price (g : Geometry) (p : Plan A O E)
    (h : Weighted k v A w) (hk : 0 < k) (hv : 41*k ≤ 12*v)
    (sub : eight ⊆ Weighted.fours A) (free : ∀ F ∈ Weighted.fours A, Free F) (s : S ∈ A) :
    (126-30*O.card)*w S + addition O.card S (w S) ≤
      price O E S*w S + 6*(if S.card = 4 then w S else 0) := by
  unfold addition
  by_cases size : S.card = 4
  · have f : S ∈ Weighted.fours A := mem_filter.mpr ⟨s,size⟩
    obtain ⟨eq,sh⟩ := shape_four g h sub free f
    have z := Nat.mul_le_mul_right (w S) (four_price p h s size eq sh (free S f))
    simp only [ite_eq_left size,Nat.add_mul,ite_mul,Nat.zero_mul,mul_ite,Nat.mul_zero] at z ⊢
    exact z
  · have minS := mask_size h hk hv s
    have sh := projection g h (Subset.trans sub (filter_subset _ _)) s
    simp only [ite_eq_right size,Nat.mul_zero,add_zero]
    exact Nat.mul_le_mul_right (w S) (big_price p h s sh (by omega))

/-- Base charges use all types and rebate every four. In the three-owner case,
retain one whole extra unit on each four missing the last pencil. -/
theorem primary (g : Geometry) (p : Plan A O E)
    (h : Weighted k v A w) (hk : 0 < k) (hv : 41*k ≤ 12*v)
    (sub : eight ⊆ Weighted.fours A) (free : ∀ F ∈ Weighted.fours A, Free F) :
    (126-30*O.card)*v + (if O.card = 3 then 2*missed A w else 0) ≤
      (420-102*O.card)*k + 6*Weighted.fourWeight A w := by
  calc
    _ = ∑ S ∈ A, ((126-30*O.card)*w S + addition O.card S (w S)) := by
      rw [sum_add_distrib,← mul_sum,h.total,sum_added]
    _ ≤ ∑ S ∈ A, (price O E S*w S + 6*(if S.card = 4 then w S else 0)) :=
      sum_le_sum fun _ s => point_price g p h hk hv sub free s
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← sum_filter]
      exact Nat.add_le_add_right (budget p h) _

theorem secondary (g : Geometry) (p : Plan A O E)
    (h : Weighted k v A w) (hk : 0 < k) (hv : 41*k ≤ 12*v)
    (sub : eight ⊆ Weighted.fours A) (free : ∀ F ∈ Weighted.fours A, Free F)
    (shape : ∀ F ∈ Weighted.fours A, Shape F)
    (present : ninth ∈ A) (r : O.card = 3) :
    15*v ≤ 45*k + 4*(9*((4*k-v)/3)) := by
  calc
    _ = ∑ S ∈ A, 15*w S := by rw [← mul_sum,h.total]
    _ ≤ ∑ S ∈ A, (second O S*w S + 4*(rebate S*w S)) := by
      refine sum_le_sum fun S s => ?_
      have sh := projection g h (Subset.trans sub (filter_subset _ _)) s
      have low := second_price p r h s sh (mask_size h hk hv s) present free shape
      simpa only [Nat.add_mul,Nat.mul_assoc] using Nat.mul_le_mul_right (w S) low
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      exact Nat.add_le_add (budget_second p r h)
        (Nat.mul_le_mul_left 4 (nine_bound h sub present shape free).2)

end Capacity16.Pencil8
