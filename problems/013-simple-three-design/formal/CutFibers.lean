import CutKernel
import CutLocal

namespace Design16.CutFibers
open Finset
abbrev Points := Finset (Fin 16)

private def ind (i j x y : ℕ) : ℤ := if x = i ∧ y = j then 1 else 0

private theorem expand (i j : Fin 17) :
    CutKernel.orientedWeight i j =
      176 * ind 0 0 i j + 21 * (ind 0 1 i j + ind 1 0 i j)
      - 8 * (ind 0 3 i j + ind 3 0 i j) - 78 * (ind 0 7 i j + ind 7 0 i j)
      - 12 * ind 1 1 i j + 5 * (ind 1 6 i j + ind 6 1 i j) := by
  decide +revert

private theorem rect {α : Type*} (F : Finset α) (f : α → ℕ) (i j : ℕ) :
    ∑ p ∈ F ×ˢ F, ind i j (f p.1) (f p.2) =
      ((F.filter (fun x => f x = i)).card : ℤ) * (F.filter (fun x => f x = j)).card := by
  unfold ind
  rw [← Finset.sum_filter]
  have e : (F ×ˢ F).filter (fun p => f p.1 = i ∧ f p.2 = j) =
      (F.filter (fun x => f x = i)) ×ˢ (F.filter (fun x => f x = j)) := by
    ext p
    simp only [mem_filter, mem_product]
    tauto
  rw [e]
  simp

private theorem diagonal {α : Type*} [DecidableEq α] (F : Finset α)
    (f : α → ℕ) (i j : ℕ) :
    ∑ p ∈ (F ×ˢ F).filter (fun p => p.1 = p.2), ind i j (f p.1) (f p.2) =
      if i = j then ((F.filter (fun x => f x = i)).card : ℤ) else 0 := by
  let e : α ↪ α × α := ⟨fun x => (x,x), fun _ _ h => congrArg Prod.fst h⟩
  have eqset : (F ×ˢ F).filter (fun p => p.1 = p.2) = F.map e := by
    ext p
    simp only [mem_filter, mem_product, mem_map, e]
    constructor
    · rintro ⟨⟨hx, _⟩, h⟩
      exact ⟨p.1, hx, Prod.ext rfl h⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨hx,hx⟩,rfl⟩
  rw [eqset, sum_map]
  change (∑ x ∈ F, ind i j (f x) (f x)) = _
  by_cases h : i = j
  · subst j
    simp only [ind, and_self, ite_true]
    rw [← sum_filter]
    simp
  · have hz (x : α) : ind i j (f x) (f x) = 0 :=
      ite_eq_right (fun hx => h (hx.1.symm.trans hx.2))
    simp [hz, h]

private theorem offDiag {α : Type*} [DecidableEq α] (F : Finset α) (f : α → ℕ) (i j : ℕ) :
    ∑ p ∈ (F ×ˢ F).filter (fun p => p.1 ≠ p.2), ind i j (f p.1) (f p.2) =
      ((F.filter (fun x => f x = i)).card : ℤ) * (F.filter (fun x => f x = j)).card -
        (if i = j then ((F.filter (fun x => f x = i)).card : ℤ) else 0) := by
  have split := sum_filter_add_sum_filter_not (F ×ˢ F) (fun p => p.1 = p.2)
    (fun p => ind i j (f p.1) (f p.2))
  rw [diagonal, rect] at split
  linarith

private theorem twice_choose (x : ℤ) : 2 * (x * (x-1) / 2) = x * x - x := by
  obtain ⟨k, hk | hk⟩ : ∃ k : ℤ, x = 2*k ∨ x = 2*k+1 := by exact ⟨x/2, by omega⟩
  · have h : x*(x-1) = (k*(x-1))*2 := by rw [hk]; ring
    rw [h, Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0), hk]
    ring
  · have h : x*(x-1) = (x*k)*2 := by rw [hk]; ring
    rw [h, Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0), hk]
    ring

theorem physical_ordered_weight (D : Finset Points) (A : Points) :
    ∑ p ∈ (D ×ˢ D).filter (fun p => p.1 ≠ p.2),
        CutKernel.orientedWeight (A ∩ p.1).card (A ∩ p.2).card =
      2 * CutLocal.orientedWeight
        (Bisection.hist D A 0) (Bisection.hist D A 1) (Bisection.hist D A 3)
        (Bisection.hist D A 6) (Bisection.hist D A 7) := by
  let f := fun B : Points => (B ∩ A).card
  have bf (B : Points) : f B < 17 := by
    have hh := card_le_card (subset_univ (B ∩ A))
    norm_num at hh
    exact Nat.lt_succ_of_le hh
  have exp (B C : Points) :
      CutKernel.orientedWeight (A ∩ B).card (A ∩ C).card =
        176 * ind 0 0 (f B) (f C) + 21 * (ind 0 1 (f B) (f C) + ind 1 0 (f B) (f C))
        - 8 * (ind 0 3 (f B) (f C) + ind 3 0 (f B) (f C))
        - 78 * (ind 0 7 (f B) (f C) + ind 7 0 (f B) (f C))
        - 12 * ind 1 1 (f B) (f C) + 5 * (ind 1 6 (f B) (f C) + ind 6 1 (f B) (f C)) := by
    rw [inter_comm A B, inter_comm A C]
    exact expand ⟨f B, bf B⟩ ⟨f C, bf C⟩
  simp only [exp, sum_add_distrib, sum_sub_distrib, ← mul_sum, offDiag,
    Nat.reduceEqDiff, ite_false, ite_true, sub_zero]
  simp only [CutLocal.orientedWeight, Bisection.hist, f]
  have h0 := twice_choose ((Bisection.hist D A 0 : ℕ) : ℤ)
  have h1 := twice_choose ((Bisection.hist D A 1 : ℕ) : ℤ)
  simp only [Bisection.hist] at h0 h1
  nlinarith [h0,h1]



theorem physical_ordered_weight_erase (D : Finset Points) (A : Points) :
    (∑ B ∈ D, ∑ C ∈ D.erase B, CutKernel.orientedWeight (A ∩ B).card (A ∩ C).card) =
      2 * CutLocal.orientedWeight
        (Bisection.hist D A 0) (Bisection.hist D A 1) (Bisection.hist D A 3)
        (Bisection.hist D A 6) (Bisection.hist D A 7) := by
  rw [← physical_ordered_weight, sum_filter, sum_product]
  apply sum_congr rfl
  intro B _
  rw [← sum_filter]
  have e : D.erase B = D.filter (fun C => B ≠ C) := by
    ext C
    simp [ne_comm, and_comm]
  rw [e]
end Design16.CutFibers
