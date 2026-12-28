module

public import Lemma040.TetraDefs

@[expose] public section

namespace Capacity16.Tetra
open Finset Weighted
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {A : Family} {w : Row → Nat}

private theorem vertex_price : ∀ F ∈ verts, cost F = 29 := by decide +kernel
private theorem diagonal_price : ∀ F ∈ diags, cost F = 32 := by decide +kernel
private theorem total_price : (∑ i ∈ range 16, price i) = 98 := by decide +kernel

/-- Charge just the first extra unit on each larger mask of strict price. -/
private def premium (w : Row → Nat) (S : Row) : Nat :=
  if 5 ≤ S.card ∧ 28 < cost S then w S else 0

private theorem charge {k v : Nat} (h : Weighted k v A w) (hk : 3 ≤ k)
    (hv : 41*k ≤ 12*v) (eq : fours A = seven)
    (big : ∀ S ∈ A, 5 ≤ S.card → 28 ≤ cost S) :
    28*v + fourWeight A w + 3*(∑ D ∈ diags, w D) + (∑ S ∈ A, premium w S) ≤ 98*k := by
  have df : (∑ S ∈ A, if S ∈ diags then w S else 0) = ∑ D ∈ diags, w D := by
    rw [← sum_filter, diag_filter eq]
  have ff : (∑ S ∈ A, if S.card = 4 then w S else 0) = fourWeight A w := by
    rw [fourWeight, fours, sum_filter]
  calc
    _ = ∑ S ∈ A, (28*w S + (if S.card = 4 then w S else 0) +
          3*(if S ∈ diags then w S else 0) + premium w S) := by
      simp only [sum_add_distrib, ← mul_sum, h.total, df, ff]
    _ ≤ ∑ S ∈ A, cost S * w S := by
      refine sum_le_sum fun S s => ?_
      by_cases four : S.card = 4
      · have f : S ∈ seven := by
          rw [← eq]
          exact mem_filter.mpr ⟨s,four⟩
        have small : ¬(5 ≤ S.card ∧ 28 < cost S) := by omega
        rw [ite_eq_left four, premium, ite_eq_right small]
        by_cases d : S ∈ diags
        · rw [ite_eq_left d, diagonal_price S d]
          omega
        · rw [split7] at f
          have t := (mem_union.mp f).resolve_right d
          rw [ite_eq_right d, vertex_price S t]
          omega
      · have d : S ∉ diags := by
          intro hd
          have f : S ∈ seven := by rw [split7]; exact mem_union_right _ hd
          exact four (of_four eq f).2
        have lo := h.min_four hk hv s
        have size : 5 ≤ S.card := by omega
        rw [ite_eq_right four, ite_eq_right d, premium]
        by_cases dear : 5 ≤ S.card ∧ 28 < cost S
        · rw [ite_eq_left dear]
          have pay := Nat.mul_le_mul_right (w S) (show 29 ≤ cost S from dear.2)
          omega
        · rw [ite_eq_right dear]
          have pay := Nat.mul_le_mul_right (w S) (big S s size)
          omega
    _ ≤ 98*k := by
      have pay := h.price_le price
      rw [total_price] at pay
      exact pay

private theorem vertex_cap {k v : Nat} (h : Weighted k v A w)
    (eq : fours A = seven) :
    fourWeight A w ≤ 4*((4*k-v)/3) + ∑ D ∈ diags, w D := by
  have cap : (∑ F ∈ verts, w F) ≤ verts.card * ((4*k-v)/3) := by
    calc
      _ ≤ ∑ _F ∈ verts, (4*k-v)/3 := by
        refine sum_le_sum fun F f => ?_
        have g : F ∈ seven := by rw [split7]; exact mem_union_left _ f
        exact h.weight_le (of_four eq g).1 (of_four eq g).2
      _ = _ := sum_const_nat fun _ _ => rfl
  rw [verts_card] at cap
  rw [fourWeight, eq, split7, sum_union separate]
  exact Nat.add_le_add_right cap _

theorem primary {k v : Nat} (h : Weighted k v A w) (hk : 3 ≤ k)
    (hv : 41*k ≤ 12*v) (eq : fours A = seven)
    (big : ∀ S ∈ A, 5 ≤ S.card → 28 ≤ cost S) :
    8*v ≤ 27*k + 2*((4*k-v)/3) := by
  have low := h.lower hk hv
  have bound := vertex_cap h eq
  have paid := charge h hk hv eq big
  omega

theorem tight82 (h : Weighted 24 82 A w) (eq : fours A = seven)
    (big : ∀ S ∈ A, 5 ≤ S.card → 28 ≤ cost S) :
    fourWeight A w = 26 ∧ (∑ D ∈ diags, w D) = 10 ∧
      ∀ S ∈ A, 5 ≤ S.card → cost S = 28 := by
  have low := h.lower (by decide) (by decide)
  have bound := vertex_cap h eq
  have paid := charge h (by decide) (by decide) eq big
  have zero : (∑ S ∈ A, premium w S) = 0 := by omega
  refine ⟨by omega, by omega, ?_⟩
  intro S s size
  have lo := big S s size
  by_contra ne
  have dear : 5 ≤ S.card ∧ 28 < cost S := by omega
  have cut := single_le_sum (f := premium w) (fun _ _ => Nat.zero_le _) s
  rw [zero, premium, ite_eq_left dear] at cut
  have pos := h.pos S s
  omega

end Capacity16.Tetra
