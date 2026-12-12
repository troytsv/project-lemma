import Moment47
import Repeat47

open Finset
namespace Stars15.Wide

/-- Removing a row erases its contacts in both directions. The count
includes all excess meetings when a pair intersects more than twice. -/
theorem ordered_erase47 (A : Family) (p : Edge) (hp : p ∈ A) :
    ordered A = 2 * (∑ q ∈ A, extra q p) + ordered (A.erase p) := by
  have rev : (∑ q ∈ A, extra p q) = ∑ q ∈ A, extra q p := by
    apply sum_congr rfl
    intro q _
    by_cases eq : p = q
    · subst p; rfl
    simp [extra,eq,Ne.symm eq,inter_comm]
  have rest : (∑ q ∈ A.erase p, ∑ r ∈ A, extra q r) =
      ordered (A.erase p) + ∑ q ∈ A.erase p, extra q p := by
    rw [ordered,← sum_add_distrib]
    exact sum_congr rfl fun q _ => (sum_erase_add A (fun r => extra q r) hp).symm
  have diagonal := sum_erase_add A (fun q => extra q p) hp
  rw [show extra p p = 0 by simp [extra],add_zero] at diagonal
  change (∑ q ∈ A, ∑ r ∈ A, extra q r) = _
  rw [← sum_erase_add A (fun q => ∑ r ∈ A, extra q r) hp,rest,diagonal,rev]
  omega

variable (z : Wide)

/-- A surviving contact outside every row reserves at least two ordered
meetings after that row is deleted. -/
theorem ordered_row47 (t : z.F.card = 10) (bad : ¬ Stars15.Envelope.Nine z.s)
    (p : Edge) (hp : p ∈ z.F) :
    2 * (∑ q ∈ z.F, extra q p) + 2 ≤ ordered z.F := by
  rw [ordered_erase47 z.F p hp]
  apply Nat.add_le_add_left
  by_contra! low
  apply bad
  refine ⟨z.F.erase p,(erase_subset _ _).trans (filter_subset _ _),
    by rw [card_erase_of_mem hp,t], fun a ha => z.size_F (mem_erase.mp ha).2,?_⟩
  intro a ha b hb ne
  have pos := card_pos.mpr (z.four_hits a (mem_erase.mp ha).2 b (mem_erase.mp hb).2)
  have cost : extra a b ≤ ∑ q ∈ z.F.erase p, extra q b :=
    single_le_sum (f := fun q => extra q b) (fun _ _ => Nat.zero_le _) ha
  have eq := ordered_erase47 (z.F.erase p) b hb
  rw [extra,ite_eq_right ne] at cost
  omega

/-- Each four pays its own deficit once per incident excess meeting.
The row inequality bounds this total without a case split on the graph. -/
theorem ordered_cost47 (t : z.F.card = 10) (bad : ¬ Stars15.Envelope.Nine z.s) :
    10 * (ordered z.F : ℝ) + 2*z.highCost z.F ≤ ((ordered z.F : ℝ) + 4)*z.D z.F := by
  have point (p : Edge) (hp : p ∈ z.F) :
      10 * ((∑ q ∈ z.F, extra q p : ℕ) : ℝ) ≤
      2*(∑ q ∈ z.F, (extra q p : ℝ)*z.w p) + ((ordered z.F:ℝ)-2)*(5-z.w p) := by
    have count : 2*((∑ q ∈ z.F, extra q p : ℕ) : ℝ) + 2 ≤ (ordered z.F:ℝ) := by
      exact_mod_cast z.ordered_row47 t bad p hp
    rw [← sum_mul,← Nat.cast_sum]
    linarith only [mul_le_mul_of_nonneg_right count (z.deficit p hp)]
  have total := sum_le_sum point
  have hits : (∑ p ∈ z.F, ∑ q ∈ z.F, extra q p) = ordered z.F := sum_comm
  have paid : (∑ p ∈ z.F, ∑ q ∈ z.F, (extra q p : ℝ)*z.w p) = z.repeatCost z.F := sum_comm
  rw [← mul_sum,← Nat.cast_sum,hits,sum_add_distrib,← mul_sum,← mul_sum,paid] at total
  change 10 * (ordered z.F : ℝ) ≤
    2*z.repeatCost z.F + ((ordered z.F:ℝ)-2)*z.D z.F at total
  linarith only [total,z.pay z.F Subset.rfl]

theorem orders47 (cap : z.C = 93/4) (t : z.F.card = 10)
    (bad : ¬ Stars15.Envelope.Nine z.s) (small : z.D z.F ≤ 55/8) :
    4 ≤ ordered z.F ∧ ordered z.F ≤ 8 := by
  constructor
  · by_contra! low
    have zero (p : Edge) (hp : p ∈ z.F) : (∑ q ∈ z.F, extra q p) = 0 := by
      have := z.ordered_row47 t bad p hp
      omega
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < z.F.card by omega)
    have pos := z.ordered_row47 t bad p hp
    have eq : ordered z.F = 0 := by
      rw [ordered,sum_comm]
      exact sum_eq_zero zero
    omega
  · have floor := (z.ten_repeat47 cap t bad).1
    have paid := z.ordered_cost47 t bad
    have high := z.high_nonneg z.F
    have bound := mul_le_mul_of_nonneg_left small
      (show 0 ≤ (ordered z.F:ℝ)+4 by positivity)
    have upper : (ordered z.F:ℝ) < 9 := by linarith only [paid,high,bound]
    have h : ordered z.F < 9 := by exact_mod_cast upper
    omega

end Stars15.Wide
