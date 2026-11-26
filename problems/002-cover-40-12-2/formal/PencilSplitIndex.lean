import PencilSparePhysical

namespace CoverForty.PencilSpare

open Finset Incidence PencilRows

theorem split_index {B : Blocks} {slots : Fin 4 × Bool ↪ Point} {E : CenterEndpoints B slots}
    (split : SplitSpare (centers B slots) (exterior B) (B 13) (B 14)
      E.leftExterior E.rightExterior) :
    ∃ g : Fin 4 → Point, Function.Injective g ∧ (∀ i, g i ∈ centers B slots) ∧
      (∀ i, i.val < 2 → g i ∈ B 13) ∧ (∀ i, 2 ≤ i.val → g i ∈ B 14) := by
  obtain ⟨a,b,ab,left⟩ := card_eq_two.mp split.leftCard
  obtain ⟨c,d,cd,right⟩ := card_eq_two.mp split.rightCard
  have ha : a ∈ B 13 ∩ centers B slots := by rw [left]; simp
  have hb : b ∈ B 13 ∩ centers B slots := by rw [left]; simp
  have hc : c ∈ B 14 ∩ centers B slots := by rw [right]; simp
  have hd : d ∈ B 14 ∩ centers B slots := by rw [right]; simp
  have ne {x y : Point} (hx : x ∈ B 13 ∩ centers B slots)
      (hy : y ∈ B 14 ∩ centers B slots) : x ≠ y :=
    fun eq => disjoint_left.mp split.centersDisjoint hx (eq.symm ▸ hy)
  have ac := ne ha hc
  have ad := ne ha hd
  have bc := ne hb hc
  have bd := ne hb hd
  let g : Fin 4 → Point := ![a,b,c,d]
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | simp [g, ab, cd, ac, ad, bc, bd, Ne.symm ab, Ne.symm cd, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd] at h
  · intro i
    fin_cases i
    · exact (mem_inter.mp ha).2
    · exact (mem_inter.mp hb).2
    · exact (mem_inter.mp hc).2
    · exact (mem_inter.mp hd).2
  · intro i hi
    fin_cases i
    · exact (mem_inter.mp ha).1
    · exact (mem_inter.mp hb).1
    · contradiction
    · contradiction
  · intro i hi
    fin_cases i
    · contradiction
    · contradiction
    · exact (mem_inter.mp hc).1
    · exact (mem_inter.mp hd).1

end CoverForty.PencilSpare
