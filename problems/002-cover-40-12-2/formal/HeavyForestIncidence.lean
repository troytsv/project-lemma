import TripleLight

namespace CoverForty.Incidence
open Finset

/-- Points lying in every coordinate block in an edge. -/
def commonPoints (B : Blocks) (e : Finset Block) : Finset Point :=
  univ.filter (fun x => e ⊆ row B x)

@[simp] theorem commonPoints_pair (B : Blocks) (a b : Block) :
    commonPoints B {a,b} = B a ∩ B b := by
  ext x
  simp only [commonPoints,mem_filter,mem_univ,true_and,insert_subset_iff,
    singleton_subset_iff,mem_inter,row]

/-- The two physical rows are both pivots on all three common coordinates.
Their differing columns must therefore share at least eight points. -/
theorem triple_differing_edge_heavy {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {x y : Point} (ne : x ≠ y)
    {a b : Block} {S : Finset Block} (rx : row B x = insert a S)
    (ry : row B y = insert b S) (three : S.card = 3) :
    8 ≤ (commonPoints B {a,b}).card := by
  have pivots (i : Block) (hi : i ∈ S) : ({x,y} : Finset Point) ⊆ B i := by
    have left : i ∈ row B x := rx.symm ▸ mem_insert_of_mem hi
    have right : i ∈ row B y := ry.symm ▸ mem_insert_of_mem hi
    exact insert_subset (mem_filter.mp left).2 (singleton_subset_iff.mpr (mem_filter.mp right).2)
  simpa [card_pair ne] using triple_common_lower cap cov rx ry three pivots

def innerEdges (E : Finset (Finset Block)) (V : Finset Block) :=
  E.filter (fun e => e ⊆ V)

/-- Count ordered pairs of a forest edge through x and a second point on that edge.
For fixed y the induced forest uses at most one fewer edge than shared coordinates. -/
theorem heavy_slot_budget {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (E : Finset (Finset Block))
    (heavy : ∀ e ∈ E, 8 ≤ (commonPoints B e).card)
    (sparse : ∀ V, (innerEdges E V).card ≤ V.card - 1) (x : Point) :
    7 * (innerEdges E (row B x)).card + 39 + rank B x ≤ 12 * rank B x := by
  let A := innerEdges E (row B x)
  let Y := (univ : Finset Point).erase x
  have count (e) (he : e ∈ A) : 7 ≤ ∑ y ∈ Y, (if e ⊆ row B y then 1 else 0 : Nat) := by
    have h := heavy e (mem_filter.mp he).1
    have member : x ∈ commonPoints B e := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
    have eq : Y.filter (fun y => e ⊆ row B y) = (commonPoints B e).erase x := by
      ext y
      simp [Y,commonPoints]
    rw [← card_filter, eq,card_erase_of_mem member]
    omega
  have per (y : Point) : (∑ e ∈ A, if e ⊆ row B y then 1 else 0 : Nat) ≤ excess B x y := by
    have eq : A.filter (fun e => e ⊆ row B y) = innerEdges E (row B x ∩ row B y) := by
      ext e
      simp only [A,innerEdges,mem_filter,subset_inter_iff,and_assoc]
    rw [← card_filter,eq]
    exact sparse _
  have cost : 7 * A.card ≤ ∑ y ∈ Y, excess B x y := calc
    7 * A.card = ∑ _ ∈ A, (7 : Nat) := by simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ A, ∑ y ∈ Y, (if e ⊆ row B y then 1 else 0 : Nat) := sum_le_sum count
    _ = ∑ y ∈ Y, ∑ e ∈ A, (if e ⊆ row B y then 1 else 0 : Nat) := sum_comm
    _ ≤ ∑ y ∈ Y, excess B x y := sum_le_sum (fun y _ => per y)
  exact (Nat.add_le_add_right (Nat.add_le_add_right cost 39) _).trans (row_budget cap cov x)

/-- Every selected edge has at least eight points; total point slots count the
same incidences, without treating repeated point types as one point. -/
theorem heavy_slot_sum {B : Blocks} (E : Finset (Finset Block))
    (heavy : ∀ e ∈ E, 8 ≤ (commonPoints B e).card) :
    8 * E.card ≤ ∑ x, (innerEdges E (row B x)).card := calc
  8 * E.card = ∑ _ ∈ E, (8 : Nat) := by simp [Nat.mul_comm]
  _ ≤ ∑ e ∈ E, (commonPoints B e).card := sum_le_sum heavy
  _ = _ := by simp only [commonPoints,innerEdges,card_filter]; rw [sum_comm]

/-- Five heavy edges are possible in a sparse system only at the minimum
low-point population. This counts physical points even when rows coincide. -/
theorem physical_heavy_forest_slots {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (E : Finset (Finset Block))
    (heavy : ∀ e ∈ E, 8 ≤ (commonPoints B e).card)
    (sparse : ∀ V, (innerEdges E V).card ≤ V.card - 1) :
    E.card ≤ 5 ∧ (20 < (low B).card → E.card ≤ 4) := by
  have cap (i) := (full i).le
  let z (x : Point) := (innerEdges E (row B x)).card
  have budget (x) : 7 * z x + 39 + rank B x ≤ 12 * rank B x :=
    heavy_slot_budget cap cov E heavy sparse x
  have localBound (x) : z x + 8 ≤ 2 * rank B x := by
    have := budget x
    have := min_rank cap cov x
    omega
  have total : ∑ x, rank B x = 180 := by simp [total_rank,full]
  have left : ∑ x, (z x + 8) = (∑ x, z x) + 320 := by simp [sum_add_distrib]
  have right : ∑ x, 2 * rank B x = 360 := by rw [← mul_sum,total]; rfl
  have glob := sum_le_sum (s := (univ : Finset Point)) (fun x _ => localBound x)
  rw [left,right] at glob
  have weight : 8 * E.card ≤ ∑ x, z x := heavy_slot_sum E heavy
  refine ⟨by omega,?_⟩
  intro more
  have high : ∃ x, 5 < rank B x := by
    by_contra! h
    have each (x) : rank B x + (if rank B x = 4 then 1 else 0) = 5 := by
      have := min_rank cap cov x
      have := h x
      split <;> omega
    have eq := sum_congr (s₁ := (univ : Finset Point)) rfl (fun x _ => each x)
    simp only [sum_add_distrib,total,← card_filter,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul] at eq
    change 20 < (univ.filter (fun x => rank B x = 4)).card at more
    omega
  obtain ⟨j,hj⟩ := high
  have strict : z j + 8 < 2 * rank B j := by have := budget j; omega
  have lt := sum_lt_sum (s := (univ : Finset Point)) (fun x _ => localBound x)
    ⟨j,mem_univ j,strict⟩
  rw [left,right] at lt
  omega

#print axioms physical_heavy_forest_slots

end CoverForty.Incidence
