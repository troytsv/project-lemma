module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Lean.Elab.Tactic.Omega

public section

namespace Design16.PentadPilot

variable {α : Type*} [DecidableEq α]

/-- Two two-subsets disjoint from a third two-subset of a four-set are equal. -/
theorem two_rows_eq_of_disjoint_third (U X Y Z : Finset α)
    (hU : U.card ≤ 4) (hx : X ⊆ U) (hy : Y ⊆ U) (hz : Z ⊆ U)
    (hX : X.card = 2) (hY : Y.card = 2) (hZ : Z.card = 2)
    (hxz : Disjoint X Z) (hyz : Disjoint Y Z) : X = Y := by
  have hrest : (U \ Z).card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset hz, hZ]
    omega
  have hx' : X = U \ Z :=
    Finset.eq_of_subset_of_card_le (Finset.subset_sdiff.mpr ⟨hx, hxz⟩)
      (by rw [hX]; exact hrest)
  have hy' : Y = U \ Z :=
    Finset.eq_of_subset_of_card_le (Finset.subset_sdiff.mpr ⟨hy, hyz⟩)
      (by rw [hY]; exact hrest)
  exact hx'.trans hy'.symm

/-- The three residual rows on four columns cannot have just zero or one
total pair overlap. This covers zero designated pairs and one designated pair. -/
theorem residual_three_rows_impossible (U X Y Z : Finset α)
    (hU : U.card ≤ 4) (hx : X ⊆ U) (hy : Y ⊆ U) (hz : Z ⊆ U)
    (hX : X.card = 2) (hY : Y.card = 2) (hZ : Z.card = 2)
    (overlap : (X ∩ Y).card + (X ∩ Z).card + (Y ∩ Z).card ≤ 1) : False := by
  have disj (A B : Finset α) (h : (A ∩ B).card = 0) : Disjoint A B :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h)
  by_cases hxy : 0 < (X ∩ Y).card
  · have eq := two_rows_eq_of_disjoint_third U X Y Z hU hx hy hz hX hY hZ
      (disj X Z (by omega)) (disj Y Z (by omega))
    have h : (X ∩ Y).card = 2 := by simp [eq, hY]
    omega
  by_cases hxz : 0 < (X ∩ Z).card
  · have eq := two_rows_eq_of_disjoint_third U X Z Y hU hx hz hy hX hZ hY
      (disj X Y (by omega)) (disj Y Z (by omega)).symm
    have h : (X ∩ Z).card = 2 := by simp [eq, hZ]
    omega
  · have eq := two_rows_eq_of_disjoint_third U Y Z X hU hy hz hx hY hZ hX
      (disj X Y (by omega)).symm (disj X Z (by omega)).symm
    have h : (Y ∩ Z).card = 2 := by simp [eq, hZ]
    omega

/-- Three distinct marks can include at most one designated pair. -/
private theorem mate_count (p q r : Fin 6) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (if p.val / 2 = q.val / 2 then 1 else 0) +
    (if p.val / 2 = r.val / 2 then 1 else 0) +
    (if q.val / 2 = r.val / 2 then 1 else 0) ≤ 1 := by
  have npq : p.val ≠ q.val := fun h => hpq (Fin.ext h)
  have npr : p.val ≠ r.val := fun h => hpr (Fin.ext h)
  have nqr : q.val ≠ r.val := fun h => hqr (Fin.ext h)
  by_cases pq : p.val / 2 = q.val / 2 <;>
    by_cases pr : p.val / 2 = r.val / 2 <;>
    by_cases qr : q.val / 2 = r.val / 2 <;>
    simp [pq, pr, qr] <;> omega

/-- In the regular degree profile two positive columns cannot have disjoint
marked sets. Deleting them from a three-row side gives the residual obstruction. -/
theorem complementary_marked_columns_impossible (rows : Fin 6 → Finset (Fin 7))
    (zero i j : Fin 7) (hzi : zero ≠ i) (hzj : zero ≠ j) (hij : i ≠ j)
    (empty : ∀ p, zero ∉ rows p) (size : ∀ p, (rows p).card = 3)
    (first : ((Finset.univ : Finset (Fin 6)).filter fun p => i ∈ rows p).card = 3)
    (separate : ∀ p, i ∈ rows p → j ∉ rows p)
    (inter : ∀ p q, p ≠ q → (rows p ∩ rows q).card =
      if p.val / 2 = q.val / 2 then 2 else 1) : False := by
  let side := (Finset.univ : Finset (Fin 6)).filter fun p => i ∈ rows p
  have sideCard : side.card = 3 := first
  obtain ⟨p, q, r, hpq, hpr, hqr, sideEq⟩ := Finset.card_eq_three.mp sideCard
  have member (a : Fin 6) (h : a ∈ side) : i ∈ rows a := (Finset.mem_filter.mp h).2
  have hp : i ∈ rows p := member p (by simp [sideEq])
  have hq : i ∈ rows q := member q (by simp [sideEq])
  have hr : i ∈ rows r := member r (by simp [sideEq])
  let U := (((Finset.univ : Finset (Fin 7)).erase zero).erase i).erase j
  have hz : zero ∈ (Finset.univ : Finset (Fin 7)) := Finset.mem_univ _
  have hi : i ∈ (Finset.univ : Finset (Fin 7)).erase zero := by simp [hzi.symm]
  have hj : j ∈ ((Finset.univ : Finset (Fin 7)).erase zero).erase i := by
    simp [hij.symm, hzj.symm]
  have hU : U.card ≤ 4 := by
    dsimp only [U]
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi, Finset.card_erase_of_mem hz,
      Finset.card_univ, Fintype.card_fin]
  let residual (a : Fin 6) := (rows a).erase i
  have sub (a : Fin 6) (h : i ∈ rows a) : residual a ⊆ U := by
    intro b hb
    dsimp only [residual] at hb
    have hm := Finset.mem_erase.mp hb
    have bz : b ≠ zero := fun e => empty a (e ▸ hm.2)
    have bj : b ≠ j := fun e => separate a h (e ▸ hm.2)
    simp [U, hm.1, bz, bj]
  have two (a : Fin 6) (ha : i ∈ rows a) : (residual a).card = 2 := by
    dsimp only [residual]
    rw [Finset.card_erase_of_mem ha, size]
  have resPair (a b : Fin 6) (ha : i ∈ rows a) (hb : i ∈ rows b) (hab : a ≠ b) :
      (residual a ∩ residual b).card = if a.val / 2 = b.val / 2 then 1 else 0 := by
    have eq : residual a ∩ residual b = (rows a ∩ rows b).erase i := by
      ext c
      simp [residual, and_left_comm]
    rw [eq, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨ha, hb⟩), inter a b hab]
    split <;> decide
  apply residual_three_rows_impossible U (residual p) (residual q) (residual r) hU
    (sub p hp) (sub q hq) (sub r hr) (two p hp) (two q hq) (two r hr)
  rw [resPair p q hp hq hpq, resPair p r hp hr hpr, resPair q r hq hr hqr]
  exact mate_count p q r hpq hpr hqr

/-- The marked-degree profile of one zero and six threes cannot support the
five unmarked two-rows, provided no one of them lies inside a marked row. -/
theorem regular_profile_impossible
    (rows : Fin 6 → Finset (Fin 7)) (edges : Fin 5 → Finset (Fin 7)) (zero : Fin 7)
    (empty : ∀ p, zero ∉ rows p) (size : ∀ p, (rows p).card = 3)
    (two : ∀ e, (edges e).card = 2)
    (degree : ∀ i ≠ zero, ((Finset.univ : Finset (Fin 6)).filter
      fun p => i ∈ rows p).card = 3)
    (total : ∀ i, ((Finset.univ : Finset (Fin 6)).filter fun p => i ∈ rows p).card +
      ((Finset.univ : Finset (Fin 5)).filter fun e => i ∈ edges e).card = 4)
    (separate : ∀ e p, ¬edges e ⊆ rows p)
    (inter : ∀ p q, p ≠ q → (rows p ∩ rows q).card =
      if p.val / 2 = q.val / 2 then 2 else 1) : False := by
  have existsEdge : ∃ e, zero ∉ edges e := by
    by_contra! he
    have atZero := total zero
    simp [empty, he] at atZero
  obtain ⟨e, he⟩ := existsEdge
  obtain ⟨i, j, hij, edgeEq⟩ := Finset.card_eq_two.mp (two e)
  have hzi : zero ≠ i := fun h => he (by simp [edgeEq, h])
  have hzj : zero ≠ j := fun h => he (by simp [edgeEq, h])
  have separated (p : Fin 6) (hi : i ∈ rows p) (hj : j ∈ rows p) : False := by
    apply separate e p
    simp [edgeEq, Finset.insert_subset, hi, hj]
  exact complementary_marked_columns_impossible rows zero i j hzi hzj hij empty size
    (degree i hzi.symm) separated inter

end Design16.PentadPilot
