import TraceFinal
import TraceTernary
import TraceShapeCases
import TracePhysical
import TraceBoundary

/- Paper statements using the physical words. -/
namespace ShortTrace.Paper
set_option autoImplicit false

/-- The double has a twin. No other row can have two exterior marks.
    Every row meets a named cell, and one of the two columns is constant. -/
theorem double (t q : Nat) (ht : 3 ≤ t) (hq : 0 < q) (C : Code (t+2) q)
    (nd : C.Nodup) (rep : Repeated C) (tr : Traces C t)
    (x : Word (t+2) q) (hx : x ∈ C) (a b : Fin (t+2)) (ne : a ≠ b)
    (ma : Mark C x a) (mb : Mark C x b) :
    (∃ y ∈ C, y ≠ x ∧ y a = x a ∧ y b = x b) ∧
    (∀ y ∈ C, ∀ i j, i ≠ a ∧ i ≠ b → j ≠ a ∧ j ≠ b →
      Mark C y i → Mark C y j → i = j) ∧
    (∀ y ∈ C, y a = x a ∨ y b = x b) ∧
    (ConstantAt C a ∨ ConstantAt C b) := by
  have H : Shape.Setup C t := ⟨rfl,ht,nd,rep,secondMarks t q ht hq C nd rep tr,tr⟩
  have tw := H.twin hx ne ma mb
  exact ⟨tw,H.thin hx ne tw,H.meets hx ne ma mb,H.constant hx ne ma mb⟩

/-- It suffices to check suppliers whose prescribed hits include a private
    entry. All hits of the remaining suppliers are marks. -/
theorem private_hits (t q : Nat) (C : Code (t+2) q) (x : Word (t+2) q)
    (S : List (Fin (t+2))) (P : Code (t+2) q) (g : Word (t+2) q)
    (nd : C.Nodup) (rep : Repeated C) (few : TwoMarks C) (hx : x ∈ C)
    (distinct : S.Nodup) (save : P.length + 2 ≤ S.length)
    (other : ∀ y ∈ P, y ∈ C ∧ y ≠ x)
    (fill : ∀ i ∈ S, ∃ y ∈ P, y i = g i)
    (check : ∀ y ∈ P, (∃ i ∈ S, y i = g i ∧ ¬ Mark C y i) →
      TwoSlots (fun i => i ∈ S ∧ y i = g i) ∧ (∀ i, Mark C y i → i ∈ S))
    (lead : ∃ a b, a ≠ b ∧ a ∈ S ∧ b ∈ S ∧ x a = g a ∧ x b = g b) :
    Defeat C t x := by
  refine prescribe rfl nd rep few hx S P g distinct save other fill ?_ lead
  intro y hy
  by_cases owner : ∃ i ∈ S, y i = g i ∧ ¬ Mark C y i
  · obtain ⟨⟨a,b,limit⟩,all⟩ := check y hy owner
    refine ⟨a,b,?_⟩
    rintro i (hit | ⟨outside,mark⟩)
    · exact limit i hit
    · exact False.elim (outside (all i mark))
  · obtain ⟨a,b,limit⟩ := few y (other y hy).1
    refine ⟨a,b,?_⟩
    rintro i (⟨inside,hit⟩ | ⟨_,mark⟩)
    · exact limit i (Classical.byContradiction fun privateAt =>
        owner ⟨i,inside,hit,privateAt⟩)
    · exact limit i mark

theorem remainder (t q k s : Nat) (ht : 3 ≤ t) (hq : 2 ≤ q)
    (parts : q - 1 = t * k + s) (small : s < t) :
    Cutoff.Forced t q ↔ 2 ≤ k ∧ s < k := by
  have pos : 0 < t := by omega
  rw [Sharp.criterion ht hq, parts, Nat.add_comm (t*k) s,
    Nat.add_mul_div_left s k pos, Nat.div_eq_of_lt small, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]

/-- After dividing by t*q, the upper bound is 1 + 1/t and the gap
    is at most 2/q. Keep the inequality in natural numbers. -/
theorem error_bound (t q : Nat) (ht : 0 < t) (hq : 0 < q) :
    t * bound t q ≤ (t + 1) * q ∧ (t + 1) * q ≤ t * bound t q + 2 * t := by
  have identity : t * (q - 1) + t = t * q := by
    calc
      _ = t * (q - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = _ := by rw [Nat.sub_add_cancel hq]
  have div := Nat.mod_add_div (q - 1) t
  have rem := Nat.mod_lt (q - 1) ht
  rw [Nat.add_mul, Nat.one_mul]
  unfold bound
  constructor
  · by_cases h : q ≤ q - 1 + (q - 1)/t
    · rw [Nat.max_eq_right h, Nat.mul_add]
      omega
    · rw [Nat.max_eq_left (show q - 1 + (q - 1)/t ≤ q by omega)]
      omega
  · have lb := Nat.mul_le_mul_left t (Nat.le_max_right q (q - 1 + (q - 1)/t))
    rw [Nat.mul_add] at lb
    omega

/-- For every positive precision r the normalized error is below 1/r
    once q exceeds 2*r. The cleared inequality also holds at r = 0. -/
theorem rate (t r q : Nat) (ht : 0 < t) (large : 2 * r < q) :
    t * bound t q ≤ (t+1)*q ∧ r*((t+1)*q) < r*(t*bound t q) + t*q := by
  obtain ⟨hi,lo⟩ := error_bound t q ht (by omega)
  have near := Nat.mul_le_mul_left r lo
  rw [Nat.mul_add] at near
  have small : r * (2 * t) < t * q := by
    rw [← Nat.mul_assoc, Nat.mul_comm r 2, Nat.mul_comm (2*r) t]
    exact Nat.mul_lt_mul_of_pos_left large ht
  exact ⟨hi,Nat.lt_of_le_of_lt near (Nat.add_lt_add_left small _)⟩

end ShortTrace.Paper
