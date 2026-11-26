import DoubledAnchor

/-! A rank restriction for any 10-by-28 cut covered by eleven blocks. -/
namespace CoverForty.DoubledAnchor
open Finset

private theorem row_price (l h : ℕ) (few : h ≤ 3) :
    15*l + 5*h ≤ 3*(l*(l+h)) + 18 := by
  by_cases small : l ≤ 4
  · interval_cases l <;> omega
  · nlinarith [Nat.mul_le_mul_right l (show 5 ≤ l by omega),
      Nat.mul_le_mul_right h (show 5 ≤ l by omega)]

private theorem cut_reach {D : Fin 11 → Finset (Fin 38)} {G : Finset (Fin 38)}
    (size : G.card = 10) (cross : ∀ x ∈ G, ∀ y ∉ G, ∃ i, x ∈ D i ∧ y ∈ D i)
    {x : Fin 38} (hx : x ∈ G) :
    28 ≤ ∑ i ∈ univ.filter (fun i => x ∈ D i), (D i \ G).card := by
  have outside : (univ \ G).card = 28 := by simp [card_sdiff_of_subset (subset_univ G),size]
  have sub : univ \ G ⊆ (univ.filter (fun i => x ∈ D i)).biUnion (fun i => D i \ G) := by
    intro y hy
    obtain ⟨i,xi,yi⟩ := cross x hx y (mem_sdiff.mp hy).2
    exact mem_biUnion.mpr ⟨i,by simp [xi],mem_sdiff.mpr ⟨yi,(mem_sdiff.mp hy).2⟩⟩
  rw [← outside]
  exact (card_le_card sub).trans card_biUnion_le

/-- A row containing seven members of the small side can contain only
higher-replication members of that side. This restriction is local to that row. -/
theorem crowded_row_high {D : Fin 11 → Finset (Fin 38)} {G : Finset (Fin 38)}
    (cap : ∀ i, (D i).card ≤ 12) (size : G.card = 10)
    (cross : ∀ x ∈ G, ∀ y ∉ G, ∃ i, x ∈ D i ∧ y ∈ D i)
    {j : Fin 11} (crowded : 7 ≤ (D j ∩ G).card)
    {x : Fin 38} (hx : x ∈ G) (xj : x ∈ D j) :
    4 ≤ (univ.filter fun i => x ∈ D i).card := by
  let R := univ.filter fun i => x ∈ D i
  have jm : j ∈ R := mem_filter.mpr ⟨mem_univ _,xj⟩
  have pay := cut_reach size cross hx
  change 28 ≤ ∑ i ∈ R, (D i \ G).card at pay
  rw [← sum_erase_add (s := R) (f := fun i => (D i \ G).card) jm] at pay
  have bound (i : Fin 11) (hi : i ∈ R.erase j) : (D i \ G).card ≤ 11 := by
    have both := mem_inter.mpr ⟨(mem_filter.mp (mem_of_mem_erase hi)).2,hx⟩
    have pos := card_pos.mpr (show (D i ∩ G).Nonempty from ⟨x,both⟩)
    have split := card_sdiff_add_card_inter (D i) G
    have ci := cap i
    omega
  have other := sum_le_sum bound
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem jm] at other
  have split := card_sdiff_add_card_inter (D j) G
  have cj := cap j
  change 4 ≤ R.card
  omega

set_option maxHeartbeats 900000 in
/-- In an eleven-block cover of a complete 10-by-28 cut, at least four
points on the ten-point side have replication at least four. -/
theorem ten_group_high {D : Fin 11 → Finset (Fin 38)} {G : Finset (Fin 38)}
    (cap : ∀ i, (D i).card ≤ 12) (size : G.card = 10)
    (cross : ∀ x ∈ G, ∀ y ∉ G, ∃ i, x ∈ D i ∧ y ∈ D i) :
    4 ≤ (G.filter fun x => 4 ≤ (univ.filter fun i => x ∈ D i).card).card := by
  classical
  let R (x : Fin 38) := univ.filter fun i => x ∈ D i
  let H := G.filter fun x => 4 ≤ (R x).card
  let S := G \ H
  let l (i : Fin 11) := (S ∩ D i).card
  let h (i : Fin 11) := (H ∩ D i).card
  let o (i : Fin 11) := (D i \ G).card
  have hg : H ⊆ G := filter_subset _ _
  have hs : S.card + H.card = 10 := (card_sdiff_add_card_eq_card hg).trans size
  have reach (x : Fin 38) (hx : x ∈ G) : 28 ≤ ∑ i ∈ R x, o i := cut_reach size cross hx
  have bound (x : Fin 38) (hx : x ∈ G) : 3 ≤ (R x).card := by
    have m := reach x hx
    have n := sum_le_sum (s := R x) (fun i _ => (card_le_card (sdiff_subset : D i \ G ⊆ D i)).trans (cap i))
    change (∑ i ∈ R x, o i) ≤ _ at n
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at n
    omega
  have rs (x : Fin 38) (hx : x ∈ S) : (R x).card = 3 := by
    obtain ⟨xg,xh⟩ := mem_sdiff.mp hx
    have m := bound x xg
    have n : ¬ 4 ≤ (R x).card := fun hn => xh (mem_filter.mpr ⟨xg,hn⟩)
    omega
  have sum_rows (A : Finset (Fin 38)) (f : Fin 11 → ℕ) :
      (∑ x ∈ A, ∑ i ∈ R x, f i) = ∑ i, (A ∩ D i).card * f i := by
    simp only [R,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id]
    congr 2
  have row_mass (A : Finset (Fin 38)) : (∑ i, (A ∩ D i).card) = ∑ x ∈ A, (R x).card := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using (sum_rows A (fun _ => 1)).symm
  have sl : (∑ i, l i) = 3*S.card := by
    rw [show (∑ i, l i) = _ from row_mass S,sum_congr rfl rs]
    simp [mul_comm]
  have hh := sum_le_sum (s := H) (fun x hx => (mem_filter.mp hx).2)
  change (∑ _ ∈ H, 4) ≤ ∑ x ∈ H, (R x).card at hh
  rw [← row_mass] at hh
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at hh
  have pay := sum_le_sum (s := S) (fun x hx => reach x (mem_sdiff.mp hx).1)
  rw [sum_rows] at pay
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at pay
  have part (i : Fin 11) : l i + h i + o i ≤ 12 := by
    have eq : S ∩ D i = (G ∩ D i) \ (H ∩ D i) := by
      ext w
      simp only [S,mem_inter,mem_sdiff]
      tauto
    have sub : H ∩ D i ⊆ G ∩ D i := inter_subset_inter_right hg
    have p := card_sdiff_add_card_eq_card sub
    have q := card_sdiff_add_card_inter (D i) G
    rw [← eq] at p
    rw [inter_comm (D i) G] at q
    have ci := cap i
    change (S ∩ D i).card + (H ∩ D i).card + (D i \ G).card ≤ 12
    omega
  change 4 ≤ H.card
  by_contra! few
  have charge (i : Fin 11) : 15*l i+5*h i+3*(l i*o i) ≤ 36*l i+18 := by
    have small : h i ≤ H.card := card_le_card inter_subset_left
    have p := row_price (l i) (h i) (by omega)
    have q := Nat.mul_le_mul_left (l i) (part i)
    nlinarith only [p,q]
  have price := sum_le_sum (s := univ) (fun i _ => charge i)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_fin] at price
  change H.card * 4 ≤ ∑ i, h i at hh
  change S.card * 28 ≤ ∑ i, l i * o i at pay
  omega

#print axioms ten_group_high
/-- When a singleton signature fills one anchor's ten places, the other 28
residual points must meet each of its members outside the anchors. -/
theorem saturated_group_high {s : Profile} (bal : balanced s) {i : Fin 4}
    {D : Fin 11 → Finset (Fin 38)} (cap : ∀ j, (D j).card ≤ 12)
    (cov : ∀ u v, u ≠ v → Disjoint (s u) (s v) → ∃ j, u ∈ D j ∧ v ∈ D j)
    (size : (univ.filter fun w => s w = {i}).card = 10) :
    4 ≤ ((univ.filter fun w => s w = {i}).filter
      fun w => 4 ≤ (univ.filter fun j => w ∈ D j).card).card := by
  let G := univ.filter fun w => s w = {i}
  let A := univ.filter fun w => i ∈ s w
  have sub : G ⊆ A := by
    intro w hw
    have eq := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _,eq ▸ mem_singleton_self i⟩
  have same : G = A := eq_of_subset_of_card_le sub (by rw [show A.card = 10 from bal.2 i]; exact size.ge)
  apply ten_group_high cap size
  intro x hx y hy
  have sx := (mem_filter.mp hx).2
  change y ∉ G at hy
  have ny : i ∉ s y := by
    intro h
    apply hy
    rw [same]
    exact mem_filter.mpr ⟨mem_univ _,h⟩
  exact cov x y (fun eq => hy (eq ▸ hx)) (by simpa [sx] using ny)

#print axioms saturated_group_high
end CoverForty.DoubledAnchor
