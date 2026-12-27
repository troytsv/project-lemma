module

public import Lemma036.Leap

@[expose] public section

open Finset
namespace LatinGrid
variable {k n : ℕ}

def delta (p : Fin n) (a : Leap k) : ℚ := ((step a p).val:ℚ) - p.val

def changeGap (p q : Fin n) (a : Leap k) : ℚ :=
  |((step a p).val:ℚ) - (step a q).val| - |(p.val:ℚ) - q.val|

theorem delta_bound (p : Fin n) (a : Leap k) : |delta p a| ≤ k := by
  have hu : ((step a p).val:ℚ) ≤ p.val + (k:ℚ) := by exact_mod_cast (step_bound a p).1
  have hd : (p.val:ℚ) ≤ (step a p).val + (k:ℚ) := by exact_mod_cast (step_bound a p).2
  unfold delta
  apply abs_le.mpr
  constructor <;> linarith only [hu,hd]

theorem delta_mean {p : Fin n} (hp : inside k p) : avg (delta (k:=k) p) = 0 := by
  have h (d : Fin k) : (∑ b : Bool, delta p (d,b)) = 0 := by
    rw [Fintype.sum_bool]
    have hd : span d ≤ p.val := (span_le d).trans hp.1
    simp only [delta,step_interior _ hp]
    cases phase d p <;> simp [Nat.cast_sub hd]
  unfold avg
  rw [Fintype.sum_prod_type, sum_eq_zero (fun i _ => h i),zero_div]

theorem gap_change_bound (p q : Fin n) (a : Leap k) : |changeGap p q a| ≤ 2*k := by
  unfold changeGap
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add (delta_bound p a) (delta_bound q a))

theorem gap_comm (p q : Fin n) : changeGap (k:=k) p q = changeGap q p := by
  funext a
  unfold changeGap
  rw [abs_sub_comm _ ((step a q).val:ℚ),abs_sub_comm _ (q.val:ℚ)]

theorem gap_far {p q : Fin n} (hp : inside k p) (hq : inside k q)
    (h : p.val + 2*k ≤ q.val) : avg (changeGap (k:=k) p q) = 0 := by
  have e : changeGap (k:=k) p q = fun a => delta q a - delta p a := by
    funext a
    have up := step_bound a p
    have dn := step_bound a q
    have h₁ : p.val ≤ q.val := by omega
    have h₂ : (step a p).val ≤ (step a q).val := by omega
    unfold changeGap delta
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h₂)),
        abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h₁))]
    ring
  rw [e,ave_sub,delta_mean hp,delta_mean hq,sub_self]

theorem ave_abs {α : Type} [Fintype α] (f : α → ℚ) :
    |avg f| ≤ avg (fun a => |f a|) := by
  unfold avg
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) (Fintype.card α))]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

def edge (k : ℕ) (p : Fin n) : ℚ := if inside k p then 0 else 1

def near (k : ℕ) (p q : Fin n) : ℚ :=
  if q.val ≤ p.val + 2*k ∧ p.val ≤ q.val + 2*k then 1 else 0

theorem edge_nonneg (k : ℕ) (p : Fin n) : 0 ≤ edge k p := by unfold edge; split <;> decide

theorem near_nonneg (k : ℕ) (p q : Fin n) : 0 ≤ near k p q := by unfold near; split <;> decide

theorem bias_budget [NeZero k] (p q : Fin n) :
    |avg (changeGap (k:=k) p q)| ≤ 2*k*(edge k p + edge k q + near k p q) := by
  have h : |avg (changeGap (k:=k) p q)| ≤ 2*k :=
    (ave_abs _).trans (ave_le (gap_change_bound p q))
  by_cases hp : inside k p
  · by_cases hq : inside k q
    · rw [edge,edge,ite_eq_left hp,ite_eq_left hq,zero_add,zero_add,near]
      split
      · simpa using h
      next hne =>
        rcases (show p.val + 2*k ≤ q.val ∨ q.val + 2*k ≤ p.val by omega) with hf|hf
        · rw [gap_far hp hq hf,abs_zero,mul_zero]
        · rw [gap_comm,gap_far hq hp hf,abs_zero,mul_zero]
    · apply h.trans
      apply le_mul_of_one_le_right (by positivity)
      rw [edge,edge,ite_eq_left hp,ite_eq_right hq,zero_add]
      exact le_add_of_nonneg_right (near_nonneg _ _ _)
  · apply h.trans
    apply le_mul_of_one_le_right (by positivity)
    rw [edge,ite_eq_right hp,add_assoc]
    exact le_add_of_nonneg_right (add_nonneg (edge_nonneg _ _) (near_nonneg _ _ _))

end LatinGrid
