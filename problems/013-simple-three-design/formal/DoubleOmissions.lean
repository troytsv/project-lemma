import ForbiddenShell
import RootLedger
import OddIntersections

namespace Design16.FourthOrder
open Finset

private abbrev Family := Finset Points
private def singletons (F : Family) (Q : Points) (i : Fin 16) :=
  F.filter (fun B => Q ∩ B = {i})
private def singles (F : Family) (Q : Points) := F.filter (fun B => (Q ∩ B).card = 1)
private def omitting (F : Family) (x : Fin 16) := F.filter (x ∉ ·)
private def pairHits (F : Family) (x y : Fin 16) := F.filter (fun B => x ∈ B ∧ y ∈ B)
private def tripleHits (F : Family) (x y z : Fin 16) :=
  F.filter (fun B => x ∈ B ∧ y ∈ B ∧ z ∈ B)

private theorem single_sum (F : Family) (Q : Points) (test : Points → Prop)
    [DecidablePred test] :
    (∑ i ∈ Q, ((singletons F Q i).filter test).card) = ((singles F Q).filter test).card := by
  classical
  have union : Q.biUnion (fun i => (singletons F Q i).filter test) = (singles F Q).filter test := by
    ext B
    simp only [mem_biUnion, singletons, singles, mem_filter]
    constructor
    · rintro ⟨i, _, ⟨hF,he⟩, ht⟩
      exact ⟨⟨hF, by rw [he,card_singleton]⟩, ht⟩
    · rintro ⟨⟨hF,hc⟩, ht⟩
      obtain ⟨i,hi⟩ := card_eq_one.mp hc
      have mi : i ∈ Q := inter_subset_left (show i ∈ Q ∩ B from hi ▸ mem_singleton_self i)
      exact ⟨i,mi,⟨hF,hi⟩,ht⟩
  rw [← union]
  symm
  apply card_biUnion
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro B hBi hBj
  have ei := (mem_filter.mp (mem_filter.mp hBi).1).2
  have ej := (mem_filter.mp (mem_filter.mp hBj).1).2
  exact hij (Finset.singleton_injective (ei.symm.trans ej))

private theorem add_omit (F : Family) (x : Fin 16) :
    (F.filter (x ∈ ·)).card + (omitting F x).card = F.card :=
  card_filter_add_card_filter_not _

private theorem hit_two (F : Family) (x y : Fin 16) :
    F.card ≤ (pairHits F x y).card + (omitting F x).card + (omitting F y).card := by
  simp only [pairHits, omitting, card_eq_sum_ones, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro B _
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [hx,hy]

private theorem hit_three (F : Family) (x y z : Fin 16) :
    F.card ≤ (tripleHits F x y z).card + (omitting F x).card + (omitting F y).card + (omitting F z).card := by
  simp only [tripleHits, omitting, card_eq_sum_ones, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro B _
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> by_cases hz : z ∈ B <;> simp [hx,hy,hz]

private theorem third (D : Points) (hd : D.card = 4) (x y : Fin 16) (hxy : x ≠ y) :
    ∃ z ∈ D, z ≠ x ∧ z ≠ y := by
  have pos : (D \ {x,y}).Nonempty := by
    apply card_pos.mp
    have le := le_card_sdiff ({x,y} : Points) D
    rw [hd,card_pair hxy] at le
    omega
  obtain ⟨z,hz⟩ := pos
  refine ⟨z,(mem_sdiff.mp hz).1,?_⟩
  simpa only [mem_insert,mem_singleton,not_or] using (mem_sdiff.mp hz).2

private theorem triple_hit_bound (F S : Family) (design : Bisection.Design F) (sub : S ⊆ F)
    (x y z : Fin 16) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (tripleHits S x y z).card ≤ 5 := by
  have ht : ({x,y,z} : Points).card = 3 := by
    rw [card_insert_of_notMem (by simp [hxy,hxz]), card_pair hyz]
  rw [← design.2 _ ht]
  apply card_le_card
  intro B hB
  obtain ⟨hS, hx, hy, hz⟩ := mem_filter.mp hB
  exact mem_filter.mpr ⟨sub hS, by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨hx,hy,hz⟩⟩

private theorem same_omission (S : Family) (x y : Fin 16) (B : Points)
    (hB : B ∈ S) (hx : x ∉ B) (hy : y ∉ B)
    (cx : (omitting S x).card = 1) (cy : (omitting S y).card = 1) :
    (S.filter (x ∈ ·)).card ≤ (pairHits S x y).card := by
  have omission (a : Fin 16) (ha : a ∉ B) (ca : (omitting S a).card = 1) : omitting S a = {B} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨hB,ha⟩))
      (by change (omitting S a).card ≤ ({B} : Family).card; rw [ca, card_singleton])).symm
  apply card_le_card
  intro C hc
  obtain ⟨hC,hCx⟩ := mem_filter.mp hc
  have hCy : y ∈ C := by
    by_contra hn
    have m : C ∈ omitting S y := mem_filter.mpr ⟨hC,hn⟩
    have eq : omitting S x = omitting S y := (omission x hx cx).trans (omission y hy cy).symm
    rw [← eq] at m
    exact (mem_filter.mp m).2 hCx
  exact mem_filter.mpr ⟨hC,hCx,hCy⟩

private theorem shell_facts (F : Family) (design : Bisection.Design F) (Q D : Points)
    (hq : Q.card = 4) (hd : D.card = 4) (sep : Disjoint Q D)
    (one_card : ∀ i ∈ Q, (singletons F Q i).card = 4)
    (one_degree : ∀ i ∈ Q, ∀ x ∈ D, 3 ≤ ((singletons F Q i).filter (x ∈ ·)).card)
    (one_full : ∀ i ∈ Q, ∀ x ∈ D, ∀ B ∈ F, (Q ∩ B).card = 3 →
      x ∈ B → i ∈ B → ((singletons F Q i).filter (x ∈ ·)).card = 4)
    (one_exact : (∀ B ∈ F, (Q ∩ B).card = 3 → (D ∩ B).card = 0) →
      ∀ i ∈ Q, ∀ x ∈ D, ((singletons F Q i).filter (x ∈ ·)).card = 3) :
    (∀ B ∈ F, (Q ∩ B).card = 1 → (D ∩ B).card = 3) ∧
    (∀ B ∈ F, (Q ∩ B).card = 3 → (D ∩ B).card = 0) := by
  classical
  let S := singles F Q
  have sub : S ⊆ F := filter_subset _ _
  have cardS : S.card = 16 := by
    have s := single_sum F Q (fun _ => True)
    simp only [filter_true] at s
    change (∑ i ∈ Q, (singletons F Q i).card) = S.card at s
    rw [← s, sum_congr rfl one_card]
    simp [hq]
  have miss_le (i : Fin 16) (hi : i ∈ Q) (x : Fin 16) (hx : x ∈ D) :
      (omitting (singletons F Q i) x).card ≤ 1 := by
    have a := add_omit (singletons F Q i) x
    have d := one_degree i hi x hx
    rw [one_card i hi] at a
    omega
  have miss_all (x : Fin 16) (hx : x ∈ D) : (omitting S x).card ≤ 4 := by
    change ((singles F Q).filter (fun B => x ∉ B)).card ≤ 4
    rw [← single_sum F Q (fun B => x ∉ B)]
    calc
      _ ≤ ∑ _i ∈ Q, 1 := sum_le_sum fun i hi => miss_le i hi x hx
      _ = _ := by simp [hq]
  have threes (B : Points) (hB : B ∈ F) (h3 : (Q ∩ B).card = 3) :
      (D ∩ B).card = 0 := by
    by_contra notzero
    obtain ⟨x,hm⟩ := card_pos.mp (show 0 < (D ∩ B).card by omega)
    obtain ⟨hxD,hxB⟩ := mem_inter.mp hm
    have miss_small : (omitting S x).card ≤ 1 := by
      change ((singles F Q).filter (fun C => x ∉ C)).card ≤ 1
      rw [← single_sum F Q (fun C => x ∉ C)]
      calc
        _ ≤ ∑ i ∈ Q, if i ∉ B then 1 else 0 := by
          apply sum_le_sum
          intro i hi
          by_cases hiB : i ∈ B
          · have a := add_omit (singletons F Q i) x
            rw [one_card i hi, one_full i hi x hxD B hB h3 hxB hiB] at a
            change (omitting (singletons F Q i) x).card ≤ _
            rw [ite_eq_right (not_not.mpr hiB)]
            omega
          · change (omitting (singletons F Q i) x).card ≤ _
            simpa only [ite_eq_left hiB] using miss_le i hi x hxD
        _ = 1 := by
          rw [sum_boole]
          have a := card_filter_add_card_filter_not (s := Q) (fun i => i ∈ B)
          rw [filter_mem_eq_inter,h3,hq] at a
          change (Q.filter (fun i => i ∉ B)).card = 1
          exact Nat.add_left_cancel (show 3 + (Q.filter (fun i => i ∉ B)).card = 3 + 1 from a)
    have hx : x ∈ D := hxD
    have D' : (D.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx,hd]; decide)
    obtain ⟨y,hy'⟩ := D'
    obtain ⟨hyx,hy⟩ := mem_erase.mp hy'
    obtain ⟨z,hz,hzx,hzy⟩ := third D hd x y hyx.symm
    have tri := hit_three S x y z
    have ub := triple_hit_bound F S design sub x y z hyx.symm hzx.symm hzy.symm
    have my := miss_all y hy
    have mz := miss_all z hz
    omega
  have miss_eq (i : Fin 16) (hi : i ∈ Q) (x : Fin 16) (hx : x ∈ D) :
      (omitting (singletons F Q i) x).card = 1 := by
    have s := add_omit (singletons F Q i) x
    rw [one_card i hi, one_exact threes i hi x hx] at s
    omega
  have no_shared (i : Fin 16) (hi : i ∈ Q) (x y : Fin 16) (hx : x ∈ D) (hy : y ∈ D)
      (hxy : x ≠ y) (B : Points) (hB : B ∈ singletons F Q i)
      (hxB : x ∉ B) (hyB : y ∉ B) : False := by
    have even := odd_intersection_through_pair F design Q x y hxy
      (fun h => (disjoint_left.mp sep h) hx) (fun h => (disjoint_left.mp sep h) hy)
      (by rw [hq]; decide)
    have odd (C : Points) : Odd (C ∩ Q).card ↔ (Q ∩ C).card = 1 ∨ (Q ∩ C).card = 3 := by
      rw [inter_comm]
      have up : (Q ∩ C).card ≤ 4 := (card_le_card inter_subset_left).trans_eq hq
      interval_cases (Q ∩ C).card <;> decide
    have parity : Even (pairHits S x y).card := by
      have filters : F.filter (fun C => x ∈ C ∧ y ∈ C ∧ Odd (C ∩ Q).card) =
          pairHits S x y := by
        ext C
        simp only [odd C, pairHits, S, singles, mem_filter]
        constructor
        · rintro ⟨hF,hxC,hyC,one | three⟩
          · exact ⟨⟨hF,one⟩,hxC,hyC⟩
          · have nonempty : (D ∩ C).Nonempty := ⟨x,mem_inter.mpr ⟨hx,hxC⟩⟩
            have pos := card_pos.mpr nonempty
            rw [threes C hF three] at pos
            omega
        · rintro ⟨⟨hF,one⟩,hxC,hyC⟩
          exact ⟨hF,hxC,hyC,Or.inl one⟩
      rwa [filters] at even
    let score (j : Fin 16) := (pairHits (singletons F Q j) x y).card
    have all_score (j : Fin 16) (hj : j ∈ Q) : 2 ≤ score j := by
      have e := hit_two (singletons F Q j) x y
      rw [one_card j hj, miss_eq j hj x hx, miss_eq j hj y hy] at e
      exact (show 2 ≤ (pairHits (singletons F Q j) x y).card by omega)
    have special : 3 ≤ score i := by
      have e := same_omission (singletons F Q i) x y B hB hxB hyB (miss_eq i hi x hx) (miss_eq i hi y hy)
      rw [one_exact threes i hi x hx] at e
      exact e
    have others : 6 ≤ ∑ j ∈ Q.erase i, score j := by
      calc
        _ = ∑ _j ∈ Q.erase i, 2 := by simp [card_erase_of_mem hi,hq]
        _ ≤ _ := sum_le_sum fun j hj => all_score j (mem_erase.mp hj).2
    have split := sum_erase_add Q score hi
    have total : (∑ j ∈ Q, score j) = (pairHits S x y).card :=
      single_sum F Q (fun C => x ∈ C ∧ y ∈ C)
    have low : 9 ≤ (pairHits S x y).card := by omega
    obtain ⟨z,hz,hzx,hzy⟩ := third D hd x y hxy
    have ub := triple_hit_bound F S design sub x y z hxy hzx.symm hzy.symm
    have le := miss_all z hz
    have e : ((pairHits S x y).filter (z ∈ ·)).card = (tripleHits S x y z).card := by
      congr 1
      ext C
      simp only [pairHits,tripleHits,mem_filter]
      tauto
    have small : (omitting (pairHits S x y) z).card ≤ (omitting S z).card := by
      apply card_le_card
      intro C hC
      obtain ⟨hp,hn⟩ := mem_filter.mp hC
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1,hn⟩
    have budget := add_omit (pairHits S x y) z
    rw [e] at budget
    have par := Nat.even_iff.mp parity
    omega
  refine ⟨?_,threes⟩
  intro B hB h1
  obtain ⟨i,ei⟩ := card_eq_one.mp h1
  have hi : i ∈ Q := inter_subset_left (show i ∈ Q ∩ B from ei ▸ mem_singleton_self i)
  let H := singletons F Q i
  have inH : B ∈ H := mem_filter.mpr ⟨hB,ei⟩
  have missing_cap (C : Points) (hC : C ∈ H) : (D.filter (· ∉ C)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra hxy
    obtain ⟨hxD,hxC⟩ := mem_filter.mp hx
    obtain ⟨hyD,hyC⟩ := mem_filter.mp hy
    exact no_shared i hi x y hxD hyD hxy C hC hxC hyC
  have missing_total : (∑ C ∈ H, (D.filter (· ∉ C)).card) = 4 := by
    calc
      _ = ∑ C ∈ H, ∑ x ∈ D, if x ∉ C then 1 else 0 := by
        apply sum_congr rfl
        intro C _
        rw [sum_boole]
        rfl
      _ = ∑ x ∈ D, ∑ C ∈ H, if x ∉ C then 1 else 0 := sum_comm
      _ = ∑ _x ∈ D, 1 := by
        apply sum_congr rfl
        intro x hx
        rw [sum_boole]
        exact miss_eq i hi x hx
      _ = _ := by simp [hd]
  have others : (∑ C ∈ H.erase B, (D.filter (· ∉ C)).card) ≤ 3 := by
    calc
      _ ≤ ∑ _C ∈ H.erase B, 1 := sum_le_sum fun C hC => missing_cap C (mem_erase.mp hC).2
      _ = _ := by simp [card_erase_of_mem inH, H, one_card i hi]
  have split := sum_erase_add H (fun C => (D.filter (· ∉ C)).card) inH
  have cap := missing_cap B inH
  have partition := card_filter_add_card_filter_not (s := D) (fun x => x ∈ B)
  rw [filter_mem_eq_inter,hd] at partition
  omega

theorem no_four_double_quartet (F : Family) (design : Bisection.Design F) (Q D : Points)
    (hq : Q.card = 4) (hd : D.card = 4) (sep : Disjoint Q D)
    (anchors : (F.filter (Q ⊆ ·)).card = 4)
    (doubles : ∀ x ∈ D, ((F.filter (Q ⊆ ·)).filter (x ∈ ·)).card = 2) : False := by
  classical
  have hcard (i : Fin 16) (hi : i ∈ Q) : (singletons F Q i).card = 4 :=
    root_single_card F Q i design.1 design.2 hq anchors hi
  have raw (i : Fin 16) (hi : i ∈ Q) (x : Fin 16) (hx : x ∈ D) :
      ((singletons F Q i).filter (x ∈ ·)).card + 1 + ((rootMisses F Q i).filter (x ∈ ·)).card =
        4 + ((rootTriples F Q).filter (x ∈ ·)).card := by
    have hxQ : x ∉ Q := fun h => (disjoint_left.mp sep h) hx
    have e := root_single_degree F Q i x design.1 design.2 hq hi hxQ
    rw [show ((rootAnchors F Q).filter (x ∈ ·)).card = 2 from doubles x hx] at e
    exact e
  have subset (i : Fin 16) (hi : i ∈ Q) (x : Fin 16) :
      (rootMisses F Q i).filter (x ∈ ·) ⊆ (rootTriples F Q).filter (x ∈ ·) := by
    rw [root_misses_eq F Q i hq hi]
    intro B hB
    have h := mem_filter.mp hB
    exact mem_filter.mpr ⟨(mem_filter.mp h.1).1,h.2⟩
  have hdegree (i : Fin 16) (hi : i ∈ Q) (x : Fin 16) (hx : x ∈ D) :
      3 ≤ ((singletons F Q i).filter (x ∈ ·)).card := by
    have a := raw i hi x hx
    have b := card_le_card (subset i hi x)
    omega
  have hfull (i : Fin 16) (hi : i ∈ Q) (x : Fin 16) (hx : x ∈ D)
      (B : Points) (hB : B ∈ F) (h3 : (Q ∩ B).card = 3) (hxB : x ∈ B) (hiB : i ∈ B) :
      ((singletons F Q i).filter (x ∈ ·)).card = 4 := by
    have ne : (rootMisses F Q i).filter (x ∈ ·) ≠ (rootTriples F Q).filter (x ∈ ·) := by
      intro eq
      have hT : B ∈ (rootTriples F Q).filter (x ∈ ·) := mem_filter.mpr ⟨mem_filter.mpr ⟨hB,h3⟩,hxB⟩
      rw [← eq, root_misses_eq F Q i hq hi] at hT
      exact (mem_filter.mp (mem_filter.mp hT).1).2 hiB
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset i hi x,ne⟩)
    have le := card_le_card (filter_subset (x ∈ ·) (singletons F Q i))
    have e := raw i hi x hx
    rw [hcard i hi] at le
    omega
  have hexact (threes : ∀ B ∈ F, (Q ∩ B).card = 3 → (D ∩ B).card = 0)
      (i : Fin 16) (hi : i ∈ Q) (x : Fin 16) (hx : x ∈ D) :
      ((singletons F Q i).filter (x ∈ ·)).card = 3 := by
    have empty : (rootTriples F Q).filter (x ∈ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B hB
      have h := mem_filter.mp hB
      have hT := mem_filter.mp h.1
      have pos := card_pos.mpr (show (D ∩ B).Nonempty from ⟨x,mem_inter.mpr ⟨hx,h.2⟩⟩)
      rw [threes B hT.1 hT.2] at pos
      omega
    have le := card_le_card (subset i hi x)
    have e := raw i hi x hx
    rw [empty, card_empty] at le e
    omega
  obtain ⟨hs,ht⟩ := shell_facts F design Q D hq hd sep hcard hdegree hfull hexact
  exact forbidden_quartet_shell F Q D design.1 design.2 hq hd sep anchors doubles hs ht

#print axioms no_four_double_quartet
end Design16.FourthOrder
