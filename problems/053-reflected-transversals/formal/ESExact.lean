import ESReduce
import ESView

namespace CriticalJoin.Greedy
open Finset RealPrice
set_option autoImplicit false
universe u v

variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ}

/-- Keep the original indexed columns, with exact loads on W and no increase
in mass. The output may be used either on the retained IDs or on all of I. -/
theorem sparse_exact (nn : ∀ i ∈ I, 0 ≤ x i) (hx : ExactLoad I F W x) :
    ∃ (J : Finset ι) (y : ι → ℝ), J ⊆ I ∧ (∀ i ∈ J, 0 < x i) ∧
      (∀ i ∈ J, 0 < y i) ∧ (∀ i ∈ J, 0 < orig F W i) ∧
      (∀ i, i ∉ J → y i = 0) ∧ J.card ≤ W.card ∧
      ExactLoad J F W y ∧ ExactLoad I F W y ∧
      mass I y = mass J y ∧ mass J y ≤ mass I x ∧
      (∀ i, 0 ≤ y i) ∧ (∀ i ∈ J, y i ≤ 1) ∧ I.filter (fun i => 0 < y i) = J := by
  obtain ⟨J,y,sub,old,pos,live,hz,size,le,rows⟩ := reduce_loads F W nn
  have ex : ExactLoad J F W y := fun a ha => (rows a ha).trans (hx a ha)
  obtain ⟨hI,heq,ny,cap,fil⟩ := sparse_view sub pos hz live ex
  exact ⟨J,y,sub,old,pos,live,hz,size,ex,hI,heq,le,ny,cap,fil⟩

end CriticalJoin.Greedy
