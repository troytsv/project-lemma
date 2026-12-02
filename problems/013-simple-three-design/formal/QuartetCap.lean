import FourthOrder

namespace Design16.FourthOrder
open Finset

private abbrev Family := Finset Points
private def through (D : Family) (W : Points) := D.filter (W ⊆ ·)
private def single (D : Family) (Q : Points) (i : Fin 16) :=
  D.filter (fun B => Q ∩ B = {i})

private theorem ledger (D : Family) (Q W : Points) (i : Fin 16)
    (hi : i ∈ Q) (hwi : i ∈ W) (hq : Q.card = 4)
    (noThree : ∀ B ∈ D, (Q ∩ B).card ≠ 3) :
    (through (single D Q i) W).card + (∑ j ∈ Q.erase i, (through D (insert j W)).card) =
      (through D W).card + 2 * (through D (Q ∪ W)).card := by
  let F := through D W
  have a : through (single D Q i) W = F.filter (fun B => Q ∩ B = {i}) := by
    ext B; simp only [through,single,F,mem_filter]; tauto
  have b (j : Fin 16) : through D (insert j W) = F.filter (j ∈ ·) := by
    ext B; simp only [through,F,mem_filter,insert_subset_iff]; tauto
  have c : through D (Q ∪ W) = F.filter (Q ⊆ ·) := by
    ext B; simp only [through,F,mem_filter,union_subset_iff]; tauto
  rw [a,c]
  simp_rw [b]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.mul_sum]
  rw [sum_comm (s := Q.erase i) (t := F), ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro B hB
  obtain ⟨hBD,hWB⟩ := mem_filter.mp hB
  let P := Q ∩ B
  have hp : i ∈ P := mem_inter.mpr ⟨hi,hWB hwi⟩
  have h1 := card_pos.mpr (show P.Nonempty from ⟨i,hp⟩)
  have h4 : P.card ≤ 4 := (card_le_card inter_subset_left).trans_eq hq
  have h3 : P.card ≠ 3 := noThree B hBD
  have filters : (Q.erase i).filter (· ∈ B) = P.erase i := by
    ext j; simp [P,and_assoc]
  have hsum : (∑ j ∈ Q.erase i, if j ∈ B then 1 else 0) = P.card - 1 := by
    rw [sum_boole, filters, card_erase_of_mem hp]
    rfl
  have hs : Q ∩ B = {i} ↔ P.card = 1 := by
    constructor
    · intro h; simp [P,h]
    · intro h
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hp) (by simp [h])).symm
  have hf : Q ⊆ B ↔ P.card = 4 := by
    constructor
    · intro h; simp [P,inter_eq_left.mpr h,hq]
    · intro h
      have e : P = Q := eq_of_subset_of_card_le inter_subset_left (by omega)
      rw [← e]; exact inter_subset_right
  simp only [hs,hf,hsum]
  interval_cases P.card <;> simp_all

theorem four_set_bound (D : Family) (Q : Points)
    (sz : ∀ B ∈ D, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (D.filter (T ⊆ ·)).card = 5)
    (hq : Q.card = 4) : (D.filter (Q ⊆ ·)).card ≤ 4 := by
  classical
  change (through D Q).card ≤ 4
  let F := through D Q
  have cQ : (Q.powersetCard 3).Nonempty := card_pos.mp (by rw [card_powersetCard,hq]; decide)
  obtain ⟨T,hT⟩ := cQ
  have up : F.card ≤ 5 := by
    have s : F ⊆ through D T := by
      intro B hB
      obtain ⟨hD,hQB⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨hD,(mem_powersetCard.mp hT).1.trans hQB⟩
    simpa [through,bal T (mem_powersetCard.mp hT).2] using card_le_card s
  by_contra h
  change ¬ F.card ≤ 4 at h
  have hF : F.card = 5 := by omega
  have noThree (B : Points) (hB : B ∈ D) : (Q ∩ B).card ≠ 3 := by
    intro h3
    have s : F ⊆ through D (Q ∩ B) := by
      intro A hA
      exact mem_filter.mpr ⟨(mem_filter.mp hA).1,inter_subset_left.trans (mem_filter.mp hA).2⟩
    have e : F = through D (Q ∩ B) :=
      eq_of_subset_of_card_le s (by simp [through,hF,bal _ h3])
    have hBF : B ∈ F := by rw [e]; exact mem_filter.mpr ⟨hB,inter_subset_right⟩
    have hQB : Q ⊆ B := (mem_filter.mp hBF).2
    simp [inter_eq_left.mpr hQB,hq] at h3
  have counts (P : Points) (hp : P.card ≤ 3) : (through D P).card = multiplicity P.card :=
    lower D id sz bal P hp
  have count_point (i : Fin 16) : (through D {i}).card = 35 := by
    rw [counts _ (by simp),card_singleton]
    rfl
  have count_pair (a b : Fin 16) (hn : a ≠ b) : (through D {a,b}).card = 14 := by
    rw [counts _ (by rw [card_pair hn]; decide),card_pair hn]
    rfl
  have single_count (i : Fin 16) (hi : i ∈ Q) : (single D Q i).card = 3 := by
    have l := ledger D Q {i} i hi (mem_singleton_self i) hq noThree
    have s : through (single D Q i) {i} = single D Q i := by
      refine filter_eq_self.mpr ?_
      intro B hb
      have hb' := (mem_filter.mp hb).2
      apply singleton_subset_iff.mpr
      exact (mem_inter.mp (show i ∈ Q ∩ B from hb' ▸ mem_singleton_self i)).2
    have sum_pair : (∑ j ∈ Q.erase i, (through D (insert j {i})).card) = 42 := by
      calc
        _ = ∑ _j ∈ Q.erase i, 14 := sum_congr rfl (fun j hj => count_pair j i (mem_erase.mp hj).1)
        _ = _ := by simp [card_erase_of_mem hi,hq]
    rw [s,sum_pair,count_point,union_eq_left.mpr (singleton_subset_iff.mpr hi)] at l
    change (single D Q i).card + 42 = 35 + 2 * F.card at l
    omega
  let outside : Points := univ \ Q
  let t (x : Fin 16) := (through F {x}).card
  have single_degree (i x : Fin 16) (hi : i ∈ Q) (hx : x ∉ Q) :
      (through (single D Q i) {x}).card + 1 = 2 * t x := by
    have hix : i ≠ x := fun he => hx (he ▸ hi)
    have l := ledger D Q {i,x} i hi (mem_insert_self _ _) hq noThree
    have s : through (single D Q i) {i,x} = through (single D Q i) {x} := by
      ext B
      simp only [through,single,filter_filter,mem_filter,insert_subset_iff,singleton_subset_iff]
      have hm : Q ∩ B = {i} → i ∈ B := fun e =>
        (mem_inter.mp (show i ∈ Q ∩ B from e ▸ mem_singleton_self i)).2
      tauto
    have f : through D (Q ∪ {i,x}) = through F {x} := by
      ext B
      simp only [through,F,filter_filter,mem_filter,union_subset_iff,insert_subset_iff,singleton_subset_iff]
      have hm : Q ⊆ B → i ∈ B := fun hs => hs hi
      tauto
    have sum_triple : (∑ j ∈ Q.erase i, (through D (insert j {i,x})).card) = 15 := by
      calc
        _ = ∑ _j ∈ Q.erase i, 5 := by
          apply sum_congr rfl
          intro j hj
          have hji := (mem_erase.mp hj).1
          have hjx : j ≠ x := fun e => hx (e ▸ (mem_erase.mp hj).2)
          exact bal _ (by rw [card_insert_of_notMem (by simp [hji,hjx]),card_pair hix])
        _ = _ := by simp [card_erase_of_mem hi,hq]
    rw [s,sum_triple,count_pair i x hix,f] at l
    change (through (single D Q i) {x}).card + 15 = 14 + 2 * t x at l
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < Q.card)
  have t_range (x : Fin 16) (hx : x ∈ outside) : 1 ≤ t x ∧ t x ≤ 2 := by
    have degree := single_degree i x hi (mem_sdiff.mp hx).2
    have cap := card_le_card (filter_subset (fun B => ({x} : Points) ⊆ B) (single D Q i))
    change (through (single D Q i) {x}).card ≤ (single D Q i).card at cap
    rw [single_count i hi] at cap
    omega
  have total : (∑ x ∈ outside, t x) = 15 := by
    calc
      _ = ∑ x ∈ outside, ∑ B ∈ F, (if x ∈ B then 1 else 0 : Nat) := by simp [t,through]
      _ = ∑ B ∈ F, (outside.filter (· ∈ B)).card := by
        rw [sum_comm]
        exact sum_congr rfl (fun B _ => sum_boole (· ∈ B) outside)
      _ = ∑ _B ∈ F, 3 := by
        apply sum_congr rfl
        intro B hb
        obtain ⟨hbD,hQB⟩ := mem_filter.mp hb
        have fs : outside.filter (· ∈ B) = B \ Q := by
          ext x; simp [outside,and_comm]
        rw [fs,card_sdiff_of_subset hQB,sz B hbD,hq]
      _ = _ := by simp [hF]
  let H := outside.filter (fun x => t x = 2)
  have hc : H.card = 3 := by
    have ex : (∑ x ∈ outside, t x) = outside.card + H.card := by
      calc
        _ = ∑ x ∈ outside, (1 + if t x = 2 then 1 else 0) := by
          apply sum_congr rfl
          intro x hx
          have ht := t_range x hx
          split <;> omega
        _ = _ := by simp [sum_add_distrib,H]
    have hu : outside.card = 12 := by
      change ((univ : Points) \ Q).card = 12
      rw [card_sdiff_of_subset (subset_univ Q),card_univ,Fintype.card_fin,hq]
    omega
  have inside (a : Fin 16) (ha : a ∈ Q) : single D Q a ⊆ through D H := by
    intro B hb
    refine mem_filter.mpr ⟨(mem_filter.mp hb).1, ?_⟩
    intro x hx
    obtain ⟨ho,ht⟩ := mem_filter.mp hx
    have hdeg := single_degree a x ha (mem_sdiff.mp ho).2
    rw [ht] at hdeg
    have hsub : through (single D Q a) {x} ⊆ single D Q a := filter_subset _ _
    have eq : through (single D Q a) {x} = single D Q a :=
      eq_of_subset_of_card_le hsub (by rw [single_count a ha]; omega)
    have win : B ∈ through (single D Q a) {x} := by rwa [eq]
    exact singleton_subset_iff.mp (mem_filter.mp win).2
  obtain ⟨j,hj,hn⟩ : ∃ j ∈ Q, j ≠ i := by
    obtain ⟨j,hh⟩ := card_pos.mp (by rw [card_erase_of_mem hi,hq]; decide : 0 < (Q.erase i).card)
    exact ⟨j,(mem_erase.mp hh).2,(mem_erase.mp hh).1⟩
  have disj : Disjoint (single D Q i) (single D Q j) := by
    refine disjoint_left.mpr ?_
    intro B ha hb
    have he : ({j} : Points) = {i} := (mem_filter.mp hb).2.symm.trans (mem_filter.mp ha).2
    exact hn (Finset.singleton_injective he)
  have fit := card_le_card (union_subset (inside i hi) (inside j hj))
  rw [card_union_of_disjoint disj,single_count i hi,single_count j hj] at fit
  change 3 + 3 ≤ (D.filter (H ⊆ ·)).card at fit
  rw [bal H hc] at fit
  omega

end Design16.FourthOrder

#print axioms Design16.FourthOrder.four_set_bound
