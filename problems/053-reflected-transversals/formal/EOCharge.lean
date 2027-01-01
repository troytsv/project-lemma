import EOSupport
import PriceScalar

namespace CriticalJoin.Terminal
open Finset RealPrice Restrict Restrict.Common Greedy
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W U S : Finset α} {x : ι → ℝ}

namespace Singleton

/-- The bill for any group of disappearing IDs is bounded above by the
complete deletion cost. In particular, distinct copies remain distinct. -/
theorem charge (tr : Traces I F W x U) {J : Finset ι} {D : Finset α}
    (sub : J ⊆ dead I F U D) :
    cost J (orig F W) x ≤ lost I F W x U D := by
  delta lost RealPrice.cost
  apply sum_le_sum_of_subset_of_nonneg sub
  intro i hi _
  have pos := (RealPrice.basic (tr.2.2.2.2.2 i (mem_filter.mp hi).1).1).1
  exact le_trans (by norm_num : (0 : ℝ) ≤ 2) pos.le

private theorem overlap {a b d e f : ℝ} (ca : 69/4 ≤ a) (cb : 69/4 ≤ b)
    (total : d + e = a + b) (dg : d ≤ f) (upper : f < 23) : 23/2 < e := by
  linarith only [ca, cb, total, dg, upper]

/-- A singleton hit by a triple forces a violation of at least one of the
two required strict deletion bounds. This alternative requires no failure. -/
theorem two_or_four (tr : Traces I F W x U)
    (price : ∀ {a : α}, a ∈ U →
      69/4 ≤ cost ((active I F U).filter fun i => a ∈ F i) (orig F W) x)
    (side : EndSide I F U S) (one : S.card = 1)
    {i : ι} (hi : i ∈ active I F S) (triple : (F i ∩ U).card = 3) :
    ∃ D ⊆ U, (D.card = 2 ∧ rank I F D ≤ 1 ∧ 23/2 ≤ lost I F W x U D) ∨
      (D.card = 4 ∧ rank I F D ≤ 2 ∧ 23 ≤ lost I F W x U D) := by
  classical
  have small : ∀ j ∈ active I F U, (F j ∩ U).card ≤ 3 :=
    fun j hj => (tr.2.2.2.2.2 j hj).2.2.2
  obtain ⟨a, au, z, zu, az, G, sub, four, cover, either, both⟩ :=
    localize small side one hi triple
  let A := (active I F U).filter fun j => a ∈ F j
  let B := (active I F U).filter fun j => z ∈ F j
  have hits : A ∪ B ⊆ dead I F U G := by
    intro j hj
    rcases mem_union.mp hj with ja | jz
    · obtain ⟨m, l⟩ := mem_filter.mp ja
      exact mem_filter.mpr ⟨m, either j m (Or.inl l)⟩
    · obtain ⟨m, r⟩ := mem_filter.mp jz
      exact mem_filter.mpr ⟨m, either j m (Or.inr r)⟩
  have ca : 69/4 ≤ cost A (orig F W) x := price au
  have cb : 69/4 ≤ cost B (orig F W) x := price zu
  have bills : cost (A ∪ B) (orig F W) x + cost (A ∩ B) (orig F W) x =
      cost A (orig F W) x + cost B (orig F W) x := by
    delta RealPrice.cost
    exact sum_union_inter
  by_cases expensive : 23 ≤ lost I F W x U G
  · exact ⟨G, sub, Or.inr ⟨four, cover, expensive⟩⟩
  have intersection : 23/2 < cost (A ∩ B) (orig F W) x := by
    exact overlap ca cb bills (charge tr hits) (lt_of_not_ge expensive)
  have paid : A ∩ B ⊆ dead I F U {a,z} := by
    intro j hj
    obtain ⟨ja, jz⟩ := mem_inter.mp hj
    obtain ⟨m, l⟩ := mem_filter.mp ja
    exact mem_filter.mpr ⟨m, (both j m l (mem_filter.mp jz).2).subset⟩
  have existsID : (A ∩ B).Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty] at intersection
    delta RealPrice.cost at intersection
    rw [sum_empty] at intersection
    exact not_lt_of_ge (by norm_num : (0 : ℝ) ≤ 23/2) intersection
  obtain ⟨j, hj⟩ := existsID
  obtain ⟨ja, jz⟩ := mem_inter.mp hj
  have ji := (mem_active.mp (mem_filter.mp ja).1).1
  have byOne : rank I F {a,z} ≤ 1 := by
    have inc : ({a,z} : Finset α) ⊆ F j := insert_subset (mem_filter.mp ja).2
      (singleton_subset_iff.mpr (mem_filter.mp jz).2)
    calc
      rank I F {a,z} ≤ ({j} : Finset ι).card :=
        id_bound (singleton_subset_iff.mpr ji)
          (fun b hb => ⟨j, mem_singleton_self _, inc hb⟩)
      _ = 1 := card_singleton _
  exact ⟨{a,z}, insert_subset au (singleton_subset_iff.mpr zu),
    Or.inl ⟨card_pair az, byOne, intersection.le.trans (charge tr paid)⟩⟩

end Singleton
end CriticalJoin.Terminal
