module

public import Lemma031.Core15

@[expose] public section

open Finset
namespace Stars15.Inverse

theorem incidences (A : Family) (P : Edge) (w : Edge → ℕ) :
    (∑ p ∈ A, (P ∩ p).card * w p) = ∑ x ∈ P, ∑ p ∈ star A x, w p := by
  simp only [star,sum_filter]
  rw [sum_comm (s := P)]
  apply sum_congr rfl
  intro p _
  rw [← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul]

theorem incidences_one (A : Family) (P : Edge) :
    (∑ p ∈ A, (P ∩ p).card) = ∑ x ∈ P, deg A x := by
  simpa [deg] using incidences A P (fun _ => 1)

theorem load_sum (A : Family) (P : Edge) (w : Edge → ℝ) :
    (∑ p ∈ A, ((P ∩ p).card : ℝ) * w p) = ∑ x ∈ P, load A w x := by
  simp only [load,star,sum_filter]
  rw [sum_comm (s := P)]
  apply sum_congr rfl
  intro p _
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]

end Stars15.Inverse
