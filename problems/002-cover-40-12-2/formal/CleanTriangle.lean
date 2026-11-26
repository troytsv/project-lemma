import IncidenceFrame

namespace CoverForty.Incidence
open Finset

/-- If a set omits at most eight low points and has no unit-intersection
triangle, its twelve members spend all their excess on unit charges. -/
theorem clean_triangle_boundary {B : Blocks} {C : Finset Point}
    (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B)
    (sub : C ⊆ low B) (large : (low B).card ≤ C.card + 8)
    (noTriangle : ¬ ∃ x ∈ C, ∃ y ∈ C, ∃ z ∈ C,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ hits B x y = 1 ∧ hits B x z = 1 ∧ hits B y z = 1) :
    (low B).card = 20 ∧ C.card = 12 ∧
      ∀ x ∈ C, ∑ y ∈ (low B).erase x, bonus B x y = 0 := by
  classical
  let N (x : Point) := (C.erase x).filter (fun y => hits B x y = 1)
  let D (x : Point) := (C.erase x).filter (fun y => hits B x y ≠ 1)
  have low20 := (population cap cov).1
  have C12 : 12 ≤ C.card := by omega
  have budget (x : Point) (hx : x ∈ C) : ∑ y ∈ univ.erase x, excess B x y ≤ 5 := by
    have h := row_budget cap cov x
    have rank4 : rank B x = 4 := (mem_filter.mp (sub hx)).2
    omega
  have dsub (x : Point) : D x ⊆ univ.erase x :=
    (filter_subset _ _).trans (erase_subset_erase _ (subset_univ _))
  have charge (x y : Point) (hy : y ∈ D x) : 1 ≤ excess B x y := by
    have pos := positive_hits cov x y
    have ne := (mem_filter.mp hy).2
    unfold excess
    omega
  have charged (x : Point) (S : Finset Point) (hs : S ⊆ D x) :
      S.card ≤ ∑ y ∈ S, excess B x y := by
    simpa using sum_le_sum (s := S) (f := fun _ => 1) (fun y hy => charge x y (hs hy))
  have d5 (x : Point) (hx : x ∈ C) : (D x).card ≤ 5 := by
    have bound := sum_le_sum_of_subset (f := excess B x) (dsub x)
    exact (charged x _ (Subset.refl _)).trans (bound.trans (budget x hx))
  have partition (x : Point) (hx : x ∈ C) : (N x).card + (D x).card + 1 = C.card := by
    have alone : Disjoint (N x) (D x) := disjoint_left.mpr fun y hy hz =>
      (mem_filter.mp hz).2 (mem_filter.mp hy).2
    have split : N x ∪ D x = C.erase x := by
      ext y
      by_cases h : hits B x y = 1 <;> simp [N,D,h]
    rw [← card_union_of_disjoint alone,split]
    exact card_erase_add_one hx
  have nbr (x : Point) (hx : x ∈ C) : (N x).Nonempty := by
    have p := partition x hx
    have d := d5 x hx
    exact card_pos.mp (by omega)
  have dis (x : Point) (hx : x ∈ C) (y : Point) (hy : y ∈ N x) :
      Disjoint (N x) (N y) := by
    apply disjoint_left.mpr
    intro z hzx hzy
    obtain ⟨hyx,oneXY⟩ := mem_filter.mp hy
    obtain ⟨hzx,oneXZ⟩ := mem_filter.mp hzx
    obtain ⟨hzy,oneYZ⟩ := mem_filter.mp hzy
    exact noTriangle ⟨x,hx,y,mem_of_mem_erase hyx,z,mem_of_mem_erase hzx,
      (mem_erase.mp hyx).1.symm,(mem_erase.mp hzx).1.symm,(mem_erase.mp hzy).1.symm,
      oneXY,oneXZ,oneYZ⟩
  have n6 (x : Point) (hx : x ∈ C) : (N x).card ≤ 6 := by
    obtain ⟨y,hy⟩ := nbr x hx
    have subC (t : Point) : N t ⊆ C := (filter_subset _ _).trans (erase_subset _ _)
    have le := card_le_card (union_subset (subC x) (subC y))
    rw [card_union_of_disjoint (dis x hx y hy)] at le
    have h := subC x hy
    have p := partition y h
    have d := d5 y h
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < C.card)
  have ex := n6 x hx
  have dx := d5 x hx
  have px := partition x hx
  have ceq : C.card = 12 := by omega
  refine ⟨by omega,ceq,?_⟩
  intro x hx
  have eD : (D x).card = 5 := by
    have e := n6 x hx
    have f := d5 x hx
    have p := partition x hx
    omega
  have lowExcess (y : Point) (hy : y ∈ (low B).erase x) : excess B x y ≤ 1 := by
    have hy' : y ∈ (univ : Finset Point).erase x :=
      erase_subset_erase x (subset_univ (low B)) hy
    have sub' : insert y ((D x).erase y) ⊆ univ.erase x :=
      insert_subset hy' ((erase_subset _ _).trans (dsub x))
    have le := sum_le_sum_of_subset (f := excess B x) sub'
    rw [sum_insert (notMem_erase _ _)] at le
    have cost := charged x ((D x).erase y) (erase_subset _ _)
    have card : 4 ≤ ((D x).erase y).card := by
      by_cases yD : y ∈ D x
      · have eq := card_erase_add_one yD
        omega
      · rw [erase_eq_of_notMem yD,eD]
        decide
    have cap5 := budget x hx
    omega
  apply sum_eq_zero
  intro y hy
  have e := lowExcess y hy
  unfold bonus
  split_ifs <;> omega

#print axioms clean_triangle_boundary
end CoverForty.Incidence
