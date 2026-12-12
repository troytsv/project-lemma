import Cells22

open Finset
namespace Stars15.Grid
open Inverse

/-- A weight on a family has no prescribed value on other subsets. -/
noncomputable def restricted (s : Family) (w : Edge → ℝ) (p : Edge) : ℝ :=
  if p ∈ s then w p else 0

namespace Naming
variable {z : Model} {c : Chart z} (n : Naming c)

noncomputable def array (i : Fin 4) (j : Fin 3) : ℝ :=
  restricted z.s z.w (n.q (i,j))

theorem nonneg (i j) : 0 ≤ n.array i j := by
  unfold array restricted
  split
  · exact z.hw _ (by assumption)
  · exact le_rfl

theorem positive (h : Frame z) (b : Cell) : 0 < n.array b.1 b.2 ↔ n.q b ∈ z.s := by
  change 0 < restricted z.s z.w (n.q b) ↔ _
  rw [restricted]
  split
  · exact iff_of_true (h.positive _ (by assumption)) (by assumption)
  · exact iff_of_false (lt_irrefl _) (by assumption)

/-- Unlisted cells add zero to either margin. -/
theorem transfer_sum (h : Frame z) (f : Edge → ℝ) :
    (∑ p ∈ z.G, f p * z.w p) = ∑ b : Cell, f (n.q b) * n.array b.1 b.2 := by
  have eq : z.G = (univ.filter (fun b => n.q b ∈ z.s)).image n.q := by
    ext p
    constructor
    · intro hp
      obtain ⟨b,rfl⟩ := n.cover h hp
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).1⟩,rfl⟩
    · intro hp
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨(mem_filter.mp hb).2, by rw [q_size]; decide⟩
  rw [eq,sum_image n.q_inj.injOn,sum_filter]
  apply sum_congr rfl
  intro b _
  change _ = _ * restricted z.s z.w (n.q b)
  rw [restricted,mul_ite,mul_zero]

theorem rowSum (h : Frame z) (i) : ∑ j, n.array i j = 9 := by
  have e := n.transfer_sum h (fun p => if p ∩ old z = (c.cls i).val then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul,n.oldPart h,Subtype.val_inj,c.cls.injective.eq_iff] at e
  rw [← sum_filter,h.row_sum _ (c.cls i).property,Fintype.sum_prod_type] at e
  simpa only [sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,ite_true] using e.symm

theorem colSum (h : Frame z) (j) : ∑ i, n.array i j = 12 := by
  have e := n.transfer_sum h (fun p => if n.σ (extra j) ∉ p then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul,n.missing] at e
  rw [← sum_filter,h.col_sum _ (n.others j),Fintype.sum_prod_type] at e
  simpa only [sum_ite_eq',mem_univ,ite_true] using e.symm

end Naming
end Stars15.Grid
