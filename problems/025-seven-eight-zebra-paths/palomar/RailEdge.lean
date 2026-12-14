module

public import RailCore

@[expose] public section

namespace Splice
open Zebra Finset
set_option maxHeartbeats 1100000

theorem edge {n : ℕ} (hn : 9 ≤ n) : Separates (@Move 8 n) paint := by
  intro x y e
  let d := fun (u v : ℕ) => max u v - min u v
  change (d x.1.val y.1.val = 2 ∧ d x.2.val y.2.val = 3) ∨
    (d x.1.val y.1.val = 3 ∧ d x.2.val y.2.val = 2) at e
  unfold d at e
  by_cases u : x.1.val=3 ∨ x.1.val=4
  · left; rcases u with h|h <;> simp [paint,h]
  by_cases v : y.1.val=3 ∨ y.1.val=4
  · right; left; rcases v with h|h <;> simp [paint,h]
  have choices :
      (x.1.val=0 ∧ y.1.val=2) ∨ (x.1.val=2 ∧ y.1.val=0) ∨
      (x.1.val=7 ∧ y.1.val=5) ∨ (x.1.val=5 ∧ y.1.val=7) ∨
      (x.1.val=2 ∧ y.1.val=5) ∨ (x.1.val=5 ∧ y.1.val=2) := by omega
  rcases choices with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩ <;> simp only [paint,r,s] <;> norm_num
  · have := horiz (s:=1) hn y.2.isLt x.2.isLt (by omega)
    tauto
  · have := horiz (s:=1) hn x.2.isLt y.2.isLt (by omega)
    tauto
  · have := horiz (s:=2) hn y.2.isLt x.2.isLt (by omega)
    tauto
  · have := horiz (s:=2) hn x.2.isLt y.2.isLt (by omega)
    tauto
  · exact vert hn x.2.isLt y.2.isLt (by omega)
  · have := vert hn y.2.isLt x.2.isLt (by omega)
    tauto

theorem zeros {n : ℕ} : (univ.filter (fun x : Cell 8 n => paint x = 0)).card ≤
    2*n+2*(cuts n).card := by
  have rail_ne (j s : ℕ) (h : 1 ≤ s) (l : s ≤ 2) : rail n j s ≠ 0 := by
    unfold rail
    split_ifs <;> omega
  have rung_zero (j s : ℕ) (h : 1 ≤ s) (l : s ≤ 2) (e : rung n j s=0) : removed n j := by
    unfold rung at e
    split_ifs at e <;> omega
  let B := bundle 3 4 (univ : Finset (Fin n))
  let C := bundle 2 5 (cuts n)
  have sub : (univ.filter (fun x : Cell 8 n => paint x = 0)) ⊆ B ∪ C := by
    intro x hx
    have h := (mem_filter.mp hx).2
    simp only [B,C,bundle,cuts,mem_union,mem_product,mem_insert,mem_singleton,mem_filter,mem_univ,true_and,and_true,Fin.ext_iff]
    change (x.1.val=3 ∨ x.1.val=4) ∨ ((x.1.val=2 ∨ x.1.val=5) ∧ removed n x.2.val)
    have a := rail_ne x.2.val 1 (by decide) (by decide)
    have b := rail_ne x.2.val 2 (by decide) (by decide)
    have c := rung_zero x.2.val 1 (by decide) (by decide)
    have d := rung_zero x.2.val 2 (by decide) (by decide)
    simp only [paint] at h
    split_ifs at h <;> try omega
    · exact Or.inr ⟨Or.inl (by omega), c h⟩
    · exact Or.inr ⟨Or.inr (by omega), d h⟩
  refine (card_le_card sub).trans ((card_union_le B C).trans ?_)
  unfold B C
  rw [bundle_size 3 4 _ (by decide),bundle_size 2 5 _ (by decide), card_univ,Fintype.card_fin]

#print axioms edge
#print axioms zeros
end Splice

