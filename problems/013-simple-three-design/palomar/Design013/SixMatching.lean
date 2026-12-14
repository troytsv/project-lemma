module

public import Design013.SaturatedFive
public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace Design16.SixMatching
open Finset

abbrev Points := Finset (Fin 16)
abbrev Family := Finset Points

private def Adj (X Y : Points) : Prop := (Y ∩ X).card = 6

private instance (X Y : Points) : Decidable (Adj X Y) :=
  inferInstanceAs (Decidable ((Y ∩ X).card = 6))

private theorem adj_symm {X Y : Points} (h : Adj X Y) : Adj Y X := by
  simpa [Adj, inter_comm] using h

private def nb (D : Family) (X : Points) : Family := D.filter (Adj X)

private theorem matching_of_five_separation (D : Family)
    (sz : ∀ B ∈ D, B.card = 7)
    (separate : ∀ Q X Y Z : Points, Q.card = 5 →
      X ∈ D → Y ∈ D → Z ∈ D → X ≠ Y → X ≠ Z → Y ≠ Z →
      Q ⊆ X → Q ⊆ Y → Q ⊆ Z → (X ∩ Y).card = 5)
    (X : Points) (hX : X ∈ D) :
    (nb D X).card ≤ 1 := by
  apply card_le_one.mpr
  intro Y hy Z hz
  obtain ⟨hy,hXY⟩ := mem_filter.mp hy
  obtain ⟨hz,hXZ⟩ := mem_filter.mp hz
  by_contra hYZ
  have nXY : X ≠ Y := by
    intro h
    subst Y
    simp [Adj,sz X hX] at hXY
  have nXZ : X ≠ Z := by
    intro h
    subst Z
    simp [Adj,sz X hX] at hXZ
  have ub : ((Y ∩ X) ∪ (Z ∩ X)).card ≤ 7 := by
    rw [← sz X hX]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have v := card_union_add_card_inter (Y ∩ X) (Z ∩ X)
  have e1 : (Y ∩ X).card = 6 := hXY
  have e2 : (Z ∩ X).card = 6 := hXZ
  obtain ⟨Q,hQ,q5⟩ := exists_subset_card_eq
    (show 5 ≤ ((Y ∩ X) ∩ (Z ∩ X)).card by omega)
  have XQ : Q ⊆ X := hQ.trans (inter_subset_left.trans inter_subset_right)
  have YQ : Q ⊆ Y := hQ.trans (inter_subset_left.trans inter_subset_left)
  have ZQ : Q ⊆ Z := hQ.trans (inter_subset_right.trans inter_subset_left)
  have eq := separate Q X Y Z q5 hX hy hz nXY nXZ hYZ XQ YQ ZQ
  have e := adj_symm hXY
  change (X ∩ Y).card = 6 at e
  omega

private noncomputable def rootCode : Points → ℕ :=
  fun X => (Fintype.equivFin Points X).val

private theorem rootCode_inj : Function.Injective rootCode :=
  fun _ _ h => (Fintype.equivFin Points).injective (Fin.ext h)

private theorem half_edges (D : Family) (sz : ∀ B ∈ D, B.card = 7)
    (count : D.card = 80) (matching : ∀ X ∈ D, (nb D X).card ≤ 1) :
    ((D ×ˢ D).filter (fun p => Adj p.1 p.2 ∧ rootCode p.1 < rootCode p.2)).card ≤ 40 := by
  let E := (D ×ˢ D).filter (fun p => Adj p.1 p.2)
  let L := E.filter (fun p => rootCode p.1 < rootCode p.2)
  let R := E.filter (fun p => ¬ rootCode p.1 < rootCode p.2)
  have noEq {x y : Points} (hx : x ∈ D) (hxy : Adj x y) : rootCode x ≠ rootCode y := by
    intro hh
    have h := rootCode_inj hh
    subst y
    simp [Adj, sz x hx] at hxy
  have equal : L.card = R.card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      have ee := mem_filter.mp hp
      have e := mem_filter.mp ee.1
      have mem := mem_product.mp e.1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem.2,mem.1⟩,adj_symm e.2⟩,
        (Nat.not_lt.mpr ee.2.le)⟩
    · intro p hp
      have ee := mem_filter.mp hp
      have e := mem_filter.mp ee.1
      have mem := mem_product.mp e.1
      have ne := noEq mem.1 e.2
      have rev : rootCode p.2 < rootCode p.1 := by omega
      change p.swap ∈ E.filter (fun q => rootCode q.1 < rootCode q.2)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem.2,mem.1⟩,adj_symm e.2⟩,rev⟩
    · intro p _
      cases p
      rfl
    · intro p _
      cases p
      rfl
  have split : L.card + R.card = E.card := card_filter_add_card_filter_not (s := E) _
  have deg : E.card = ∑ X ∈ D, (nb D X).card := by
    simp only [E, nb, card_eq_sum_ones, sum_filter, sum_product]
  have bnd := sum_le_sum (g := fun _ => (1 : ℕ)) matching
  rw [show (∑ _X ∈ D, (1 : ℕ)) = D.card by simp] at bnd
  have leq : (D ×ˢ D).filter (fun p => Adj p.1 p.2 ∧ rootCode p.1 < rootCode p.2) = L := by
    ext p
    simp [L,E,and_assoc]
  rw [leq]
  omega

private def GoodRoot (D : Family) (R : Points) : Prop :=
  ∀ a b : Fin 16, ({a,b} : Points) = R →
    ∀ S : Points, S.card = 6 → Disjoint S R →
      ¬ (insert a S ∈ D ∧ insert b S ∈ D)

private def edgeRoot (p : Points × Points) : Points := (p.1 \ p.2) ∪ (p.2 \ p.1)

private theorem edgeRoot_comm (X Y : Points) : edgeRoot (X,Y) = edgeRoot (Y,X) := by
  simp [edgeRoot,union_comm]

private theorem insert_parts {a b : Fin 16} {S : Points} (hab : a ≠ b)
    (ha : a ∉ S) (hb : b ∉ S) :
    insert a S ∩ insert b S = S ∧ edgeRoot (insert a S, insert b S) = {a,b} := by
  have part {x y : Fin 16} (hxy : x ≠ y) (hx : x ∉ S) :
      insert x S \ insert y S = {x} := by
    ext z
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | hz, hn⟩
      · rfl
      · exact False.elim (hn (Or.inr hz))
    · rintro rfl
      exact ⟨Or.inl rfl, not_or.mpr ⟨hxy,hx⟩⟩
  constructor
  · ext z
    simp only [mem_inter,mem_insert]
    constructor
    · rintro ⟨rfl | hz, h⟩
      · exact h.resolve_left hab
      · exact hz
    · intro hz
      exact ⟨Or.inr hz, Or.inr hz⟩
  · change (insert a S \ insert b S) ∪ (insert b S \ insert a S) = {a,b}
    rw [part hab ha,part hab.symm hb]
    simp

private theorem eighty_good_roots_of_matching (D : Finset (Finset (Fin 16)))
    (sz : ∀ B ∈ D, B.card = 7)
    (count : D.card = 80) (matching : ∀ X ∈ D, (nb D X).card ≤ 1) :
    let physical : Points → Prop := fun R =>
      ∀ a b : Fin 16, ({a,b} : Finset (Fin 16)) = R →
        ∀ S : Finset (Fin 16), S.card = 6 → Disjoint S R →
          ¬ (insert a S ∈ D ∧ insert b S ∈ D)
    80 ≤ (@Finset.filter Points physical (Classical.decPred physical)
      ((univ : Finset (Fin 16)).powersetCard 2)).card := by
  classical
  let P := (univ : Points).powersetCard 2
  let L := (D ×ˢ D).filter (fun p => Adj p.1 p.2 ∧ rootCode p.1 < rootCode p.2)
  have nP : P.card = 120 := by
    simp only [P, card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have split : (P.filter (GoodRoot D)).card + (P.filter (fun R => ¬ GoodRoot D R)).card =
      P.card := card_filter_add_card_filter_not _
  have bnd : L.card ≤ 40 := half_edges D sz count matching
  have sub : P.filter (fun R => ¬ GoodRoot D R) ⊆ L.image edgeRoot := by
    intro R hR
    obtain ⟨hR, bad⟩ := mem_filter.mp hR
    have hCard := (mem_powersetCard.mp hR).2
    unfold GoodRoot at bad
    push Not at bad
    obtain ⟨a,b,rEq,S,six,disj,hu,hv⟩ := bad
    have hab : a ≠ b := by
      intro e
      subst b
      simp [← rEq] at hCard
    have ha : a ∉ S := by
      intro hs
      apply (Finset.disjoint_left.mp disj) hs
      rw [← rEq]
      simp
    have hb : b ∉ S := by
      intro hs
      apply (Finset.disjoint_left.mp disj) hs
      rw [← rEq]
      simp
    let X := insert a S
    let Y := insert b S
    have inc := insert_parts hab ha hb
    have adj : Adj X Y := by
      unfold Adj
      rw [inter_comm]
      exact congrArg Finset.card inc.1 |>.trans six
    have root : edgeRoot (X,Y) = R := inc.2.trans rEq
    have neq : rootCode X ≠ rootCode Y := by
      intro h
      have same := rootCode_inj h
      have X7 := sz X hu
      simp [Adj,← same,X7] at adj
    rcases lt_or_gt_of_ne neq with lt | gt
    · exact mem_image.mpr ⟨(X,Y), mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,adj,lt⟩, root⟩
    · exact mem_image.mpr ⟨(Y,X), mem_filter.mpr ⟨mem_product.mpr ⟨hv,hu⟩,adj_symm adj,gt⟩,
        (edgeRoot_comm Y X).trans root⟩
  have le := (card_le_card sub).trans card_image_le
  change 80 ≤ (P.filter (GoodRoot D)).card
  omega

/-- In the physical intersection-six graph every block has degree at most one. -/
theorem physical_degree_le_one (D : Family)
    (sz : ∀ B ∈ D, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (D.filter (T ⊆ ·)).card = 5)
    (X : Points) (hX : X ∈ D) :
    (D.filter (fun Y => (Y ∩ X).card = 6)).card ≤ 1 := by
  apply matching_of_five_separation D sz _ X hX
  intro Q U V W hQ hU hV hW nUV nUW nVW qU qV qW
  have three : 3 ≤ (D.filter (Q ⊆ ·)).card := by
    have sub : ({U,V,W} : Family) ⊆ D.filter (Q ⊆ ·) := by
      intro B hb
      simp only [mem_insert,mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hU,qU⟩
      · exact mem_filter.mpr ⟨hV,qV⟩
      · exact mem_filter.mpr ⟨hW,qW⟩
    exact (by simpa [nUV,nUW,nVW] using card_le_card sub)
  have sat : (D.filter (Q ⊆ ·)).card = 3 :=
    le_antisymm (Design16.FourthOrder.five_set_count_le_three D Q sz bal hQ) three
  have sub : Q ⊆ U ∩ V := subset_inter qU qV
  have atLeast := card_le_card sub
  by_contra neq
  have d : 0 < ((U ∩ V) \ Q).card := by
    rw [card_sdiff_of_subset sub]
    omega
  obtain ⟨z,hz⟩ := card_pos.mp d
  obtain ⟨uv,qz⟩ := mem_sdiff.mp hz
  obtain ⟨uz,vz⟩ := mem_inter.mp uv
  have fewer := Design16.FourthOrder.saturated_five_outside_degree D Q z sz bal hQ sat qz
  have two : ({U,V} : Family) ⊆ (D.filter (Q ⊆ ·)).filter (z ∈ ·) := by
    intro B hb
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hU,qU⟩,uz⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hV,qV⟩,vz⟩
  have h : 2 ≤ ((D.filter (Q ⊆ ·)).filter (z ∈ ·)).card := by
    simpa [nUV] using card_le_card two
  exact (by decide : ¬ 2 ≤ 1) (h.trans fewer)

/-- At least eighty unordered pairs have disjoint one-root residual lists. -/
theorem physical_eighty_good_roots (D : Family)
    (sz : ∀ B ∈ D, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (D.filter (T ⊆ ·)).card = 5) :
    let physical : Points → Prop := fun R =>
      ∀ a b : Fin 16, ({a,b} : Points) = R →
        ∀ S : Points, S.card = 6 → Disjoint S R →
          ¬ (insert a S ∈ D ∧ insert b S ∈ D)
    80 ≤ (@Finset.filter Points physical (Classical.decPred physical)
      ((univ : Points).powersetCard 2)).card := by
  have h := Design16.FourthOrder.lower D id sz bal ∅ (by simp)
  have n : D.card = 80 := by simpa [Design16.FourthOrder.multiplicity] using h
  exact eighty_good_roots_of_matching D sz n (physical_degree_le_one D sz bal)

#print axioms physical_degree_le_one
#print axioms physical_eighty_good_roots


end Design16.SixMatching
