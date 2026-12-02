import FourthOrder
import OddDerived

namespace Design16.FourthOrder
open Finset

def rootSingletons (F : Finset Points) (Q : Points) (i : Fin 16) :=
  F.filter (fun B => Q ∩ B = {i})

def rootTriples (F : Finset Points) (Q : Points) :=
  F.filter (fun B => (Q ∩ B).card = 3)

def rootMisses (F : Finset Points) (Q : Points) (i : Fin 16) :=
  F.filter (fun B => Q ∩ B = Q.erase i)

def rootAnchors (F : Finset Points) (Q : Points) := F.filter (Q ⊆ ·)

private theorem full_iff (Q B : Points) (hq : Q.card = 4) : (Q ∩ B).card = 4 ↔ Q ⊆ B := by
  constructor
  · intro h
    have eq : Q ∩ B = Q := eq_of_subset_of_card_le inter_subset_left (by rw [h,hq])
    rw [← eq]
    exact inter_subset_right
  · intro h
    rw [inter_eq_left.mpr h,hq]

private theorem miss_iff (Q B : Points) (i : Fin 16) (hq : Q.card = 4) (hi : i ∈ Q) :
    Q ∩ B = Q.erase i ↔ (Q ∩ B).card = 3 ∧ i ∉ B := by
  have h3 : (Q.erase i).card = 3 := by rw [card_erase_of_mem hi,hq]
  constructor
  · intro e
    refine ⟨e.symm ▸ h3, ?_⟩
    intro hb
    have h := mem_inter.mpr ⟨hi,hb⟩
    rw [e] at h
    exact notMem_erase _ _ h
  · rintro ⟨h,hni⟩
    have sub : Q ∩ B ⊆ Q.erase i := by
      intro y hy
      obtain ⟨hq',hb⟩ := mem_inter.mp hy
      exact mem_erase.mpr ⟨fun e => hni (e ▸ hb),hq'⟩
    exact eq_of_subset_of_card_le sub (by rw [h,h3])

theorem root_misses_eq (F : Finset Points) (Q : Points) (i : Fin 16)
    (hq : Q.card = 4) (hi : i ∈ Q) :
    rootMisses F Q i = (rootTriples F Q).filter (fun B => i ∉ B) := by
  ext B
  simp only [rootMisses,rootTriples,mem_filter,miss_iff Q B i hq hi]
  tauto

private theorem root_ledger (F : Finset Points) (Q : Points) (i : Fin 16)
    (hq : Q.card = 4) (hi : i ∈ Q) :
    (rootSingletons F Q i).card + (∑ j ∈ Q.erase i, (F.filter (({i,j} : Points) ⊆ ·)).card) +
      (rootMisses F Q i).card =
    (F.filter (i ∈ ·)).card + 2 * (rootAnchors F Q).card + (rootTriples F Q).card := by
  simp only [rootSingletons,rootMisses,rootTriples,rootAnchors,card_eq_sum_ones,sum_filter,mul_sum]
  rw [sum_comm (s := Q.erase i) (t := F)]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro B _
  simp only [← Finset.card_eq_sum_ones (s := Q ∩ B)]
  have up := (card_le_card (inter_subset_left (s₁ := Q) (s₂ := B))).trans_eq hq
  by_cases hb : i ∈ B
  · let P := Q ∩ B
    have hp : i ∈ P := mem_inter.mpr ⟨hi,hb⟩
    have hpos := card_pos.mpr (show P.Nonempty from ⟨i,hp⟩)
    have filters : (Q.erase i).filter (· ∈ B) = P.erase i := by
      ext j; simp [P,and_assoc]
    have hsum : (∑ j ∈ Q.erase i, if ({i,j} : Points) ⊆ B then 1 else 0) = P.card - 1 := by
      simp only [insert_subset_iff,singleton_subset_iff,hb,true_and]
      rw [sum_boole,filters,card_erase_of_mem hp]
      rfl
    have singleton_iff : Q ∩ B = {i} ↔ P.card = 1 := by
      constructor
      · intro h; simp [P,h]
      · intro h
        exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hp) (by simp [h])).symm
    have hn : Q ∩ B ≠ Q.erase i := by
      intro he
      change i ∈ Q ∩ B at hp
      rw [he] at hp
      exact notMem_erase _ _ hp
    simp only [singleton_iff,← full_iff Q B hq,hsum,hn,hb,ite_true,ite_false]
    change (if P.card = 1 then 1 else 0) + (P.card - 1) + 0 =
      1 + 2 * (if P.card = 4 then 1 else 0) + (if P.card = 3 then 1 else 0)
    change P.card ≤ 4 at up
    interval_cases P.card <;> simp_all
  · have hsing : Q ∩ B ≠ {i} := fun e =>
      hb (mem_inter.mp (show i ∈ Q ∩ B from e ▸ mem_singleton_self i)).2
    have hfull : ¬ Q ⊆ B := fun h => hb (h hi)
    simp [hsing,hfull,miss_iff Q B i hq hi,hb,insert_subset_iff]

theorem root_triplets_card (F : Finset Points) (Q : Points)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hq : Q.card = 4) (anchors : (rootAnchors F Q).card = 4) :
    (rootTriples F Q).card = 4 := by
  have moment : (∑ B ∈ F, (Q ∩ B).card.choose 3) = 20 := by
    rw [← Design16.OddDerived.moments]
    calc
      _ = ∑ _S ∈ Q.powersetCard 3, 5 := by
        apply sum_congr rfl
        intro S hS
        exact bal S (mem_powersetCard.mp hS).2
      _ = _ := by norm_num [hq,card_powersetCard]
  have expansion : (∑ B ∈ F, (Q ∩ B).card.choose 3) =
      (rootTriples F Q).card + 4 * (rootAnchors F Q).card := by
    calc
      _ = ∑ B ∈ F, ((if (Q ∩ B).card = 3 then 1 else 0 : ℕ) + (if Q ⊆ B then 4 else 0)) := by
        apply sum_congr rfl
        intro B _
        simp only [← full_iff Q B hq]
        have up := (card_le_card (inter_subset_left (s₁ := Q) (s₂ := B))).trans_eq hq
        interval_cases n : (Q ∩ B).card <;> decide
      _ = _ := by simp [sum_add_distrib,rootAnchors,rootTriples,sum_ite,Nat.mul_comm]
  omega

theorem root_missing_card (F : Finset Points) (Q : Points) (i : Fin 16)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hq : Q.card = 4) (anchors : (rootAnchors F Q).card = 4) (hi : i ∈ Q) :
    (rootMisses F Q i).card = 1 := by
  let P := F.filter (Q.erase i ⊆ ·)
  have hc : P.card = 5 := bal _ (by rw [card_erase_of_mem hi,hq])
  have sub : rootAnchors F Q ⊆ P := by
    intro B hB
    obtain ⟨hf,hq'⟩ := mem_filter.mp hB
    exact mem_filter.mpr ⟨hf,(erase_subset _ _).trans hq'⟩
  have diff : P \ rootAnchors F Q = rootMisses F Q i := by
    ext B
    simp only [P,rootAnchors,rootMisses,mem_sdiff,mem_filter]
    constructor
    · rintro ⟨⟨hf,hs⟩,hn⟩
      have hni : i ∉ B := fun hb => hn ⟨hf,by
        rw [← insert_erase hi]
        exact insert_subset_iff.mpr ⟨hb,hs⟩⟩
      have e1 : Q ∩ B ⊆ Q.erase i := by
        intro y hy
        obtain ⟨h1,h2⟩ := mem_inter.mp hy
        exact mem_erase.mpr ⟨fun e => hni (e ▸ h2),h1⟩
      have e2 : Q.erase i ⊆ Q ∩ B := subset_inter (erase_subset _ _) hs
      exact ⟨hf,Subset.antisymm e1 e2⟩
    · rintro ⟨hf,he⟩
      refine ⟨⟨hf,he ▸ inter_subset_right⟩,?_⟩
      rintro ⟨_,hQB⟩
      exact (miss_iff Q B i hq hi).mp he |>.2 (hQB hi)
  rw [← diff,card_sdiff_of_subset sub,hc,anchors]

theorem root_single_card (F : Finset Points) (Q : Points) (i : Fin 16)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hq : Q.card = 4) (anchors : (rootAnchors F Q).card = 4) (hi : i ∈ Q) :
    (rootSingletons F Q i).card = 4 := by
  have eq := root_ledger F Q i hq hi
  have count_i : (F.filter (i ∈ ·)).card = 35 := by
    simpa [multiplicity] using lower F id sz bal ({i} : Points) (by simp)
  have count_ij : (∑ j ∈ Q.erase i, (F.filter (({i,j} : Points) ⊆ ·)).card) = 42 := by
    calc
      _ = ∑ _j ∈ Q.erase i, 14 := by
        apply sum_congr rfl
        intro j hj
        have h := card_pair (mem_erase.mp hj).1.symm
        simpa [h,multiplicity] using lower F id sz bal ({i,j} : Points) (by rw [h]; decide)
      _ = _ := by simp [card_erase_of_mem hi,hq]
  rw [count_i,count_ij,root_missing_card F Q i bal hq anchors hi,
    root_triplets_card F Q bal hq anchors,anchors] at eq
  omega

theorem root_single_degree (F : Finset Points) (Q : Points) (i x : Fin 16)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hq : Q.card = 4) (hi : i ∈ Q) (hx : x ∉ Q) :
    ((rootSingletons F Q i).filter (x ∈ ·)).card + 1 +
       ((rootMisses F Q i).filter (x ∈ ·)).card =
      2 * ((rootAnchors F Q).filter (x ∈ ·)).card + ((rootTriples F Q).filter (x ∈ ·)).card := by
  let X := F.filter (x ∈ ·)
  have eq := root_ledger X Q i hq hi
  have hix : i ≠ x := fun e => hx (e ▸ hi)
  have eq_ix : X.filter (i ∈ ·) = F.filter (({i,x} : Points) ⊆ ·) := by
    ext B
    simp only [X,mem_filter,insert_subset_iff,singleton_subset_iff]
    tauto
  have count_ix : (X.filter (i ∈ ·)).card = 14 := by
    rw [eq_ix]
    simpa [card_pair hix,multiplicity] using lower F id sz bal ({i,x} : Points)
      (by rw [card_pair hix]; decide)
  have count_triple : (∑ j ∈ Q.erase i, (X.filter (({i,j} : Points) ⊆ ·)).card) = 15 := by
    calc
      _ = ∑ _j ∈ Q.erase i, 5 := by
        apply sum_congr rfl
        intro j hj
        have je := (mem_erase.mp hj).1
        have jx : j ≠ x := fun e => hx (e ▸ (mem_erase.mp hj).2)
        have e : X.filter (({i,j} : Points) ⊆ ·) = F.filter (({i,j,x} : Points) ⊆ ·) := by
          ext B
          simp only [X,mem_filter,insert_subset_iff,singleton_subset_iff]
          tauto
        rw [e]
        exact bal _ (by rw [card_insert_of_notMem (by simp [je.symm,hix]),card_pair jx])
      _ = _ := by simp [card_erase_of_mem hi,hq]
  rw [count_ix,count_triple] at eq
  simp only [X,rootSingletons,rootMisses,rootAnchors,rootTriples,filter_filter,and_comm] at eq ⊢
  omega

end Design16.FourthOrder

#print axioms Design16.FourthOrder.root_single_card
#print axioms Design16.FourthOrder.root_single_degree
