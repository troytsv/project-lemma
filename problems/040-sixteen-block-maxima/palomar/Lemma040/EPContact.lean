module

public import Lemma040.EPShape
public import Lemma040.C16Fours

@[expose] public section

namespace Capacity16.Pencil8
open Finset
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {k v : Nat} {A : Family} {w : Mask → Nat}

/-- Multiplicity of fours missing the ninth point. -/
def missed (A : Family) (w : Mask → Nat) : Nat :=
  ∑ S ∈ Weighted.fours A, if (S ∩ ninth).Nonempty then 0 else w S

private theorem eight_count : eight.card = 8 := by decide +kernel

/-- A pencil meets itself four times, and meets each other pencil at least once. -/
private theorem pencil_contacts (h : Weighted k v A w) (sub : eight ⊆ Weighted.fours A)
    {S : Mask} (s : S ∈ eight) :
    8 * w S + 3 * w S ≤ ∑ P ∈ eight, (S ∩ P).card * w S := by
  have sf : S ∈ A ∧ S.card = 4 := mem_filter.mp (sub s)
  calc
    _ = ∑ P ∈ eight, (w S + (if P = S then 3 * w P else 0)) := by
      rw [sum_add_distrib, sum_ite_eq', ite_eq_left s, sum_const, Nat.nsmul_eq_mul, eight_count]
    _ ≤ _ := by
      refine sum_le_sum fun P hp => ?_
      by_cases eq : P = S
      · rw [ite_eq_left eq, eq, inter_self, sf.2]
        omega
      · rw [ite_eq_right eq, add_zero]
        exact h.hit sf.1 (mem_filter.mp (sub hp)).1

private theorem contacts_le (h : Weighted k v A w) (sub : eight ⊆ Weighted.fours A) :
    (∑ S ∈ A, ∑ P ∈ eight, (S ∩ P).card * w S) ≤ 32 * k := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _P ∈ eight, 4 * k := by
      refine sum_le_sum fun P hp => ?_
      have pf : P ∈ A ∧ P.card = 4 := mem_filter.mp (sub hp)
      simpa only [pf.2] using h.on_mask P (h.sub P pf.1)
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, eight_count, ← Nat.mul_assoc]

theorem contact (h : Weighted k v A w) (sub : eight ⊆ Weighted.fours A)
    (absent : ninth ∉ A) (shape : ∀ S ∈ Weighted.fours A, Shape S)
    (free : ∀ S ∈ Weighted.fours A, Free S) :
    8*v + 3*Weighted.fourWeight A w + missed A w ≤ 32*k ∧
    Weighted.fourWeight A w ≤ 8*((4*k-v)/3) + missed A w := by
  have pencil : ∀ S ∈ Weighted.fours A, (S ∩ ninth).Nonempty → S ∈ eight := by
    intro S sf touch
    have sa : S ∈ A ∧ S.card = 4 := mem_filter.mp sf
    have sn : S ∈ insert ninth eight := (shape S sf).full sa.2 (free S sf) touch
    rcases mem_insert.mp sn with eq | se
    · exact (absent (eq ▸ sa.1)).elim
    · exact se
  constructor
  · have extra : (∑ S ∈ A, if S.card = 4 then
        3*w S + (if (S ∩ ninth).Nonempty then 0 else w S) else 0) =
        3*Weighted.fourWeight A w + missed A w := by
      rw [← sum_filter, sum_add_distrib, ← mul_sum, Weighted.fourWeight, missed, Weighted.fours]
    calc
      _ = ∑ S ∈ A, (8*w S + (if S.card = 4 then
          3*w S + (if (S ∩ ninth).Nonempty then 0 else w S) else 0)) := by
        rw [sum_add_distrib, ← mul_sum, h.total, extra, Nat.add_assoc]
      _ ≤ ∑ S ∈ A, ∑ P ∈ eight, (S ∩ P).card * w S := by
        refine sum_le_sum fun S sa => ?_
        by_cases size : S.card = 4
        · rw [ite_eq_left size]
          have sf : S ∈ Weighted.fours A := mem_filter.mpr ⟨sa, size⟩
          by_cases touch : (S ∩ ninth).Nonempty
          · rw [ite_eq_left touch, add_zero]
            exact pencil_contacts h sub (pencil S sf touch)
          · rw [ite_eq_right touch, ← sum_mul, ((shape S sf).miss size (free S sf) touch).1]
            omega
        · rw [ite_eq_right size, add_zero]
          calc
            8*w S = ∑ _P ∈ eight, w S := by rw [sum_const, Nat.nsmul_eq_mul, eight_count]
            _ ≤ _ := sum_le_sum fun _ hp => h.hit sa (mem_filter.mp (sub hp)).1
      _ ≤ _ := contacts_le h sub
  · have cap : (∑ P ∈ eight, w P) ≤ 8*((4*k-v)/3) := by
      calc
        _ ≤ ∑ _P ∈ eight, (4*k-v)/3 := by
          refine sum_le_sum fun P hp => ?_
          have pf : P ∈ A ∧ P.card = 4 := mem_filter.mp (sub hp)
          exact h.weight_le pf.1 pf.2
        _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, eight_count]
    calc
      Weighted.fourWeight A w ≤ ∑ S ∈ Weighted.fours A,
          ((if S ∈ eight then w S else 0) + (if (S ∩ ninth).Nonempty then 0 else w S)) := by
        unfold Weighted.fourWeight
        refine sum_le_sum fun S sf => ?_
        by_cases touch : (S ∩ ninth).Nonempty
        · rw [ite_eq_left (pencil S sf touch)]
          exact Nat.le_add_right _ _
        · rw [ite_eq_right touch]
          exact Nat.le_add_left _ _
      _ = (∑ P ∈ eight, w P) + missed A w := by
        rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub, missed]
      _ ≤ _ := Nat.add_le_add_right cap _

end Capacity16.Pencil8
