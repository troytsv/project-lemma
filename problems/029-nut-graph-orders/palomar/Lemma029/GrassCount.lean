module

public import Lemma029.Grass

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Lines

def c (i : P) (l : L) : ℝ := if i.val ∈ l.val then 1 else 0

theorem col (l : L) : ∑ i, c i l = 3 := by
  have z := cardLine l
  rw [Fintype.card_subtype] at z
  simp [c,z]

theorem one {A : Type} [Fintype A] {p : A → Prop} [DecidablePred p] (h : ∃! a, p a) :
    (∑ a, if p a then (1:ℝ) else 0) = 1 := by
  obtain ⟨a,ha,u⟩ := h
  rw [sum_eq_single a,ite_eq_left ha]
  · intro b _ ne
    exact ite_eq_right (fun hb => ne (u b hb))
  · simp

def deg (i : P) := ∑ l, c i l

theorem points' (i j : P) : ∑ l, c i l * c j l = 1 + (if i=j then deg i - 1 else 0) := by
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl,add_sub_cancel]
    apply sum_congr rfl
    intro l _
    unfold c; split <;> norm_num
  rw [ite_eq_right h,add_zero,← one (two i j h)]
  apply sum_congr rfl
  intro l _
  by_cases a : i.val ∈ l.val <;> simp [c,a]

theorem thru (i : P) : ∑ l, c i l = 15 := by
  have z := sum_congr (s₁:=univ) rfl (fun j _ => points' i j)
  rw [sum_comm,sum_add_distrib,sum_const,card_univ,cardP,nsmul_eq_mul] at z
  simp only [← mul_sum,col,← sum_mul,Fintype.sum_ite_eq,deg] at z
  norm_num at z
  linarith

theorem points (i j : P) : ∑ l, c i l * c j l = 1 + (if i=j then 14 else 0) := by
  rw [points',deg,thru]
  norm_num

theorem cardL : Fintype.card L = 155 := by
  have z := sum_congr (s₁:=univ) rfl (fun i _ => thru i)
  rw [sum_comm] at z
  simp only [col,sum_const,card_univ,cardP,nsmul_eq_mul] at z
  norm_num at z
  have t : (Fintype.card L:ℝ) = 155 := by linarith
  exact_mod_cast t

theorem lines (l m : L) :
    ∑ i, c i l * c i m = 1 + (if l=m then 2 else 0) - (if far l m then 1 else 0) := by
  rw [far_iff]
  by_cases e : l=m
  · subst m
    have p : ∃ i : P, i.val ∈ l.val ∧ i.val ∈ l.val := by
      obtain ⟨⟨i,hi⟩⟩ := Fintype.card_pos_iff.mp (by rw [cardLine l]; decide :
        0 < Fintype.card {i : P // i.val ∈ l.val})
      exact ⟨i,hi,hi⟩
    rw [ite_eq_right (not_not.mpr p),ite_eq_left rfl,sub_zero,show (1:ℝ)+2 = 3 by norm_num,← col l]
    apply sum_congr rfl
    intro i _
    unfold c; split <;> norm_num
  rw [ite_eq_right e,add_zero]
  by_cases hit : ∃ i : P, i.val ∈ l.val ∧ i.val ∈ m.val
  · have h : ∃! i : P, i.val ∈ l.val ∧ i.val ∈ m.val := by
      obtain ⟨i,u,v⟩ := hit
      refine ⟨i,⟨u,v⟩,?_⟩
      rintro j ⟨x,y⟩
      by_contra hn
      exact e ((two j i hn).unique ⟨x,u⟩ ⟨y,v⟩)
    rw [ite_eq_right (not_not.mpr hit),sub_zero,← one h]
    apply sum_congr rfl
    intro i _
    by_cases a : i.val ∈ l.val <;> simp [c,a]
  rw [ite_eq_left hit,sub_self]
  apply sum_eq_zero
  intro i _
  by_cases a : i.val ∈ l.val
  · have b : i.val ∉ m.val := fun u => hit ⟨i,a,u⟩
    simp [c,b]
  simp [c,a]

end Lines
end NutInc
