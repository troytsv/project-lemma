import Bisection16

namespace Design16.FourthOrder
open Finset

def quartet_entry (F : Bisection.Family) (Q : Bisection.Points)
    (x y : Fin 16) (j : ℕ) : ℕ :=
  (F.filter (fun B => x ∈ B ∧ y ∈ B ∧ (B ∩ Q).card = j)).card

private theorem root_incidence_sum (F : Bisection.Family) (design : Bisection.Design F)
    (Q P : Bisection.Points) (hQ : Q.card = 4) (hP : P.card ≤ 2)
    (disjoint : Disjoint Q P) :
    ∑ B ∈ F.filter (P ⊆ ·), (B ∩ Q).card = 4 * Bisection.multiplicity (P.card + 1) := by
  classical
  let H := F.filter (P ⊆ ·)
  have entry (q : Fin 16) (hq : q ∈ Q) :
      (∑ B ∈ H, if q ∈ B then (1 : ℕ) else 0) = Bisection.multiplicity (P.card + 1) := by
    have hqP : q ∉ P := disjoint_left.mp disjoint hq
    have card : (insert q P).card = P.card + 1 := card_insert_of_notMem hqP
    have filters : H.filter (q ∈ ·) = F.filter (insert q P ⊆ ·) := by
      ext B
      simp only [H, mem_filter, insert_subset_iff]
      tauto
    rw [sum_boole, filters]
    change Bisection.through F (insert q P) = _
    rw [Bisection.lower F design _ (by omega), card]
  change (∑ B ∈ H, _) = _
  calc
    _ = ∑ B ∈ H, ∑ q ∈ Q, if q ∈ B then 1 else 0 := by
      apply sum_congr rfl
      intro B _
      simp [inter_comm]
    _ = ∑ q ∈ Q, ∑ B ∈ H, if q ∈ B then 1 else 0 := sum_comm
    _ = ∑ _q ∈ Q, Bisection.multiplicity (P.card + 1) :=
      sum_congr rfl fun q hq => entry q hq
    _ = _ := by simp [hQ]

private theorem residual_ledger (H : Bisection.Family) (Q : Bisection.Points)
    (hQ : Q.card = 4) :
    2 * (H.filter (fun B => (B ∩ Q).card = 0)).card +
      (H.filter (fun B => (B ∩ Q).card = 1)).card +
      (∑ B ∈ H, (B ∩ Q).card) =
    2 * H.card + 2 * (H.filter (fun B => (B ∩ Q).card = 4)).card +
      (H.filter (fun B => (B ∩ Q).card = 3)).card := by
  have one_block (B : Bisection.Points) :
      2 * (if (B ∩ Q).card = 0 then 1 else 0 : ℕ) +
        (if (B ∩ Q).card = 1 then 1 else 0) + (B ∩ Q).card =
      2 + 2 * (if (B ∩ Q).card = 4 then 1 else 0) +
        (if (B ∩ Q).card = 3 then 1 else 0) := by
    have upper : (B ∩ Q).card ≤ 4 := (card_le_card inter_subset_right).trans_eq hQ
    interval_cases h : (B ∩ Q).card <;> decide
  have tally := sum_congr (s₁ := H) rfl (fun B _ => one_block B)
  simpa only [sum_add_distrib, ← mul_sum, sum_boole, sum_const, Nat.nsmul_eq_mul,
    Nat.cast_id, Nat.mul_comm] using tally

private theorem quartet_residual_entry (F : Bisection.Family) (design : Bisection.Design F)
    (Q : Bisection.Points) (hQ : Q.card = 4) (x y : Fin 16) (hx : x ∉ Q) (hy : y ∉ Q) :
    2 * quartet_entry F Q x y 0 + quartet_entry F Q x y 1 =
      (if x = y then 14 else 8) + 2 * quartet_entry F Q x y 4 + quartet_entry F Q x y 3 := by
  let P : Bisection.Points := {x, y}
  let H := F.filter (P ⊆ ·)
  have hP : P.card ≤ 2 := by
    by_cases hxy : x = y
    · simp [P, hxy]
    · rw [show P.card = 2 from card_pair hxy]
  have disjoint : Disjoint Q P := by
    simp [P, hx, hy]
  have filters (j : ℕ) :
      (H.filter (fun B => (B ∩ Q).card = j)).card = quartet_entry F Q x y j := by
    rw [quartet_entry]
    congr 1
    ext B
    simp only [H, P, mem_filter, insert_subset_iff, singleton_subset_iff]
    tauto
  have weighted : (∑ B ∈ H, (B ∩ Q).card) = 4 * Bisection.multiplicity (P.card + 1) :=
    root_incidence_sum F design Q P hQ hP disjoint
  have size : H.card = Bisection.multiplicity P.card := Bisection.lower F design P (by omega)
  have tally := residual_ledger H Q hQ
  simp only [filters, weighted, size] at tally
  by_cases hxy : x = y
  · have one : P.card = 1 := by simp [P, hxy]
    rw [one] at tally
    norm_num [Bisection.multiplicity] at tally
    rw [ite_eq_left hxy]
    omega
  · have two : P.card = 2 := card_pair hxy
    rw [two] at tally
    norm_num [Bisection.multiplicity] at tally
    rw [ite_eq_right hxy]
    omega

theorem quartet_residual_off_diagonal (F : Bisection.Family) (design : Bisection.Design F)
    (Q : Bisection.Points) (hQ : Q.card = 4) (x y : Fin 16) (hx : x ∉ Q) (hy : y ∉ Q)
    (hxy : x ≠ y) :
    2 * quartet_entry F Q x y 0 + quartet_entry F Q x y 1 =
      8 + 2 * quartet_entry F Q x y 4 + quartet_entry F Q x y 3 := by
  simpa only [ite_eq_right hxy] using quartet_residual_entry F design Q hQ x y hx hy

theorem quartet_residual_diagonal (F : Bisection.Family) (design : Bisection.Design F)
    (Q : Bisection.Points) (hQ : Q.card = 4) (x : Fin 16) (hx : x ∉ Q) :
    2 * quartet_entry F Q x x 0 + quartet_entry F Q x x 1 =
      14 + 2 * quartet_entry F Q x x 4 + quartet_entry F Q x x 3 := by
  simpa using quartet_residual_entry F design Q hQ x x hx hx

#print axioms quartet_residual_off_diagonal
#print axioms quartet_residual_diagonal
end Design16.FourthOrder
