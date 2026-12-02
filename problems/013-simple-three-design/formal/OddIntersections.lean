import Bisection16

namespace Design16.FourthOrder
open Finset

private theorem indicator_mod_two (n : ℕ) : n % 2 = if Odd n then 1 else 0 := by
  by_cases h : Odd n
  · rw [ite_eq_left h, Nat.odd_iff.mp h]
  · rw [ite_eq_right h]
    have h' : n % 2 ≠ 1 := fun e => h (Nat.odd_iff.mpr e)
    omega

theorem odd_intersections_through_point (F : Bisection.Family) (hF : Bisection.Design F)
    (Q D : Bisection.Points) (x : Fin 16) (hQD : Disjoint Q D)
    (hxQ : x ∉ Q) (hxD : x ∉ D) (hQ : Even Q.card) :
    Even (F.filter (fun B => x ∈ B ∧ Odd (B ∩ Q).card ∧ Odd (B ∩ D).card)).card := by
  classical
  let Fx := F.filter (x ∈ ·)
  have product_count (B : Bisection.Points) :
      (B ∩ Q).card * (B ∩ D).card =
        ∑ a ∈ Q, ∑ b ∈ D, if a ∈ B ∧ b ∈ B then 1 else 0 := by
    calc
      _ = (∑ a ∈ Q, if a ∈ B then 1 else 0) *
          (∑ b ∈ D, if b ∈ B then 1 else 0) := by
            simp [inter_comm]
      _ = _ := by
        rw [sum_mul]
        apply sum_congr rfl
        intro a _
        by_cases ha : a ∈ B <;> simp [ha]
  have count_triple (a : Fin 16) (ha : a ∈ Q) (b : Fin 16) (hb : b ∈ D) :
      (∑ B ∈ Fx, if a ∈ B ∧ b ∈ B then 1 else 0) = 5 := by
    have hab : a ≠ b := fun e => (disjoint_left.mp hQD ha) (e.symm ▸ hb)
    have hax : a ≠ x := fun e => hxQ (e ▸ ha)
    have hbx : b ≠ x := fun e => hxD (e ▸ hb)
    have card : ({a, b, x} : Bisection.Points).card = 3 := by
      rw [card_insert_of_notMem (by simp [hab, hax]), card_pair hbx]
    rw [sum_boole]
    have filters : Fx.filter (fun B => a ∈ B ∧ b ∈ B) =
        F.filter (fun B => {a, b, x} ⊆ B) := by
      ext B
      simp only [Fx, mem_filter, insert_subset_iff, singleton_subset_iff]
      tauto
    rw [filters]
    exact hF.2 {a, b, x} card
  have total : (∑ B ∈ Fx, (B ∩ Q).card * (B ∩ D).card) = Q.card * (D.card * 5) := by
    calc
      _ = ∑ B ∈ Fx, ∑ a ∈ Q, ∑ b ∈ D, if a ∈ B ∧ b ∈ B then 1 else 0 := by
        exact sum_congr rfl fun B _ => product_count B
      _ = ∑ a ∈ Q, ∑ b ∈ D, ∑ B ∈ Fx, if a ∈ B ∧ b ∈ B then 1 else 0 := by
        rw [sum_comm (s := Fx) (t := Q)]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = ∑ _a ∈ Q, ∑ _b ∈ D, 5 := by
        exact sum_congr rfl fun a ha => sum_congr rfl fun b hb => count_triple a ha b hb
      _ = _ := by simp
  have even_total : Even (∑ B ∈ Fx, (B ∩ Q).card * (B ∩ D).card) := by
    rw [total]
    exact hQ.mul_right _
  have residues : (∑ B ∈ Fx, ((B ∩ Q).card * (B ∩ D).card) % 2) =
      (Fx.filter (fun B => Odd (B ∩ Q).card ∧ Odd (B ∩ D).card)).card := by
    calc
      _ = ∑ B ∈ Fx, (if Odd (B ∩ Q).card ∧ Odd (B ∩ D).card then 1 else 0 : ℕ) := by
        apply sum_congr rfl
        intro B _
        simp only [indicator_mod_two, Nat.odd_mul]
      _ = _ := by simp
  have remainder := Nat.even_iff.mp even_total
  rw [Finset.sum_nat_mod, residues] at remainder
  apply Nat.even_iff.mpr
  simpa only [Fx, filter_filter, and_assoc] using remainder

theorem odd_intersection_through_pair (F : Bisection.Family) (hF : Bisection.Design F)
    (Q : Bisection.Points) (x y : Fin 16) (hxy : x ≠ y)
    (hx : x ∉ Q) (hy : y ∉ Q) (hQ : Even Q.card) :
    Even (F.filter (fun B => x ∈ B ∧ y ∈ B ∧ Odd (B ∩ Q).card)).card := by
  have hit (B : Bisection.Points) : Odd (B ∩ {y}).card ↔ y ∈ B := by
    by_cases hb : y ∈ B <;> simp [hb]
  have h := odd_intersections_through_point F hF Q {y} x
    (disjoint_singleton_right.mpr hy) hx (by simp [hxy]) hQ
  simpa only [hit, and_left_comm, and_comm, and_assoc] using h

#print axioms odd_intersections_through_point
#print axioms odd_intersection_through_pair
end Design16.FourthOrder
