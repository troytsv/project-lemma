module

public import Design013.FourthOrder
public import Design013.OddDerived

@[expose] public section

namespace Design16.FourthOrder
open Finset

private def throughFive (F : Finset Points) (X : Points) := F.filter (X ⊆ ·)
private def overlapFive (F : Finset Points) (W : Points) (j : ℕ) :=
  F.filter (fun B => (W ∩ B).card = j)

private theorem through_moment (F : Finset Points) (W X : Points) (k : ℕ)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (disj : Disjoint X W) (hk : X.card + k ≤ 3) :
    (∑ B ∈ throughFive F X, (W ∩ B).card.choose k) = W.card.choose k * multiplicity (X.card + k) := by
  rw [← Design16.OddDerived.moments]
  calc
    _ = ∑ _P ∈ W.powersetCard k, multiplicity (X.card + k) := by
      apply sum_congr rfl
      intro P hp
      obtain ⟨sub,pc⟩ := mem_powersetCard.mp hp
      have e : (X ∪ P).card = X.card + k := by
        rw [card_union_of_disjoint (disj.mono_right sub),pc]
      have filter_eq : (throughFive F X).filter (P ⊆ ·) = F.filter ((X ∪ P) ⊆ ·) := by
        ext B; simp only [throughFive,mem_filter,union_subset_iff]; tauto
      change ((throughFive F X).filter (P ⊆ ·)).card = _
      rw [filter_eq]
      have h := lower F id sz bal (X ∪ P) (by rw [e]; exact hk)
      rw [e] at h
      exact h
    _ = _ := by simp [card_powersetCard]

private theorem hist (F : Finset Points) (W : Points) (j : ℕ) :
    (∑ B ∈ F, if (W ∩ B).card = j then 1 else 0 : ℕ) = (overlapFive F W j).card := by
  rw [sum_boole]
  rfl

private theorem full_five (F : Finset Points) (W : Points) (hw : W.card = 5) :
    overlapFive F W 5 = throughFive F W := by
  ext B
  simp only [overlapFive,throughFive,mem_filter]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · intro h
    have eq := eq_of_subset_of_card_le inter_subset_left (by rw [hw,h])
    rw [← eq]
    exact inter_subset_right
  · intro h
    rw [inter_eq_left.mpr h,hw]

private theorem five_budget (F : Finset Points) (W : Points)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hw : W.card = 5) :
    2 * (overlapFive F W 1).card + 8 * (overlapFive F W 4).card + 30 * (throughFive F W).card = 90 := by
  have m1 : (∑ B ∈ F, (W ∩ B).card) = 175 := by
    simpa [throughFive,hw,multiplicity] using through_moment F W ∅ 1 sz bal (by simp) (by decide)
  have m2 : (∑ B ∈ F, (W ∩ B).card.choose 2) = 140 := by
    simpa [throughFive,hw,multiplicity,Nat.choose] using through_moment F W ∅ 2 sz bal (by simp) (by decide)
  have m3 : (∑ B ∈ F, (W ∩ B).card.choose 3) = 50 := by
    simpa [throughFive,hw,multiplicity,Nat.choose] using through_moment F W ∅ 3 sz bal (by simp) (by decide)
  have weights : (∑ B ∈ F, (6 * (W ∩ B).card.choose 3 + 2 * (W ∩ B).card)) =
      ∑ B ∈ F, (4 * (W ∩ B).card.choose 2 + 2 * (if (W ∩ B).card = 1 then 1 else 0) +
      8 * (if (W ∩ B).card = 4 then 1 else 0) + 30 * (if (W ∩ B).card = 5 then 1 else 0)) := by
    apply sum_congr rfl
    intro B _
    have up := (card_le_card (inter_subset_left (s₁ := W) (s₂ := B))).trans_eq hw
    interval_cases n : (W ∩ B).card <;> decide
  simp only [sum_add_distrib,← mul_sum,hist,m1,m2,m3,full_five F W hw] at weights
  omega

theorem five_set_count_le_three (F : Finset Points) (W : Points)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hw : W.card = 5) : (F.filter (W ⊆ ·)).card ≤ 3 := by
  change (throughFive F W).card ≤ 3
  have w := five_budget F W sz bal hw
  omega

private theorem saturated_intersections (F : Finset Points) (W : Points)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hw : W.card = 5) (sat : (throughFive F W).card = 3) :
    ∀ B ∈ F, (W ∩ B).card ≠ 1 ∧ (W ∩ B).card ≠ 4 := by
  have weights := five_budget F W sz bal hw
  rw [sat] at weights
  have h1 : (overlapFive F W 1).card = 0 := by omega
  have h4 : (overlapFive F W 4).card = 0 := by omega
  intro B hb
  exact ⟨fun h => notMem_empty B ((card_eq_zero.mp h1) ▸ mem_filter.mpr ⟨hb,h⟩),
    fun h => notMem_empty B ((card_eq_zero.mp h4) ▸ mem_filter.mpr ⟨hb,h⟩)⟩

theorem saturated_five_outside_degree (F : Finset Points) (W : Points) (x : Fin 16)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hw : W.card = 5) (sat : (F.filter (W ⊆ ·)).card = 3) (hx : x ∉ W) :
    ((F.filter (W ⊆ ·)).filter (x ∈ ·)).card ≤ 1 := by
  classical
  let G := throughFive F {x}
  let A := throughFive F W
  have no14 := saturated_intersections F W sz bal hw sat
  have hxw : Disjoint ({x} : Points) W := by simpa using hx
  have m1 : (∑ B ∈ G, (W ∩ B).card) = 70 := by
    simpa [G,hw,multiplicity] using through_moment F W {x} 1 sz bal hxw (by simp)
  have m2 : (∑ B ∈ G, (W ∩ B).card.choose 2) = 50 := by
    simpa [G,hw,multiplicity,Nat.choose] using through_moment F W {x} 2 sz bal hxw (by simp)
  have weights : (∑ B ∈ G, 2 * (W ∩ B).card.choose 2) =
      ∑ B ∈ G, ((W ∩ B).card + 3 * (if (W ∩ B).card = 3 then 1 else 0) +
        15 * (if (W ∩ B).card = 5 then 1 else 0)) := by
    apply sum_congr rfl
    intro B hb
    have up := (card_le_card (inter_subset_left (s₁ := W) (s₂ := B))).trans_eq hw
    obtain ⟨h1,h4⟩ := no14 B (mem_filter.mp hb).1
    interval_cases n : (W ∩ B).card <;> first | contradiction | decide
  have anchor_x : throughFive G W = A.filter (x ∈ ·) := by
    ext B
    simp only [G,A,throughFive,mem_filter,singleton_subset_iff]
    tauto
  simp only [sum_add_distrib,← mul_sum,hist,m1,m2,full_five G W hw,anchor_x] at weights
  change (A.filter (x ∈ ·)).card ≤ 1
  by_contra not_small
  have no3 : (overlapFive G W 3).card = 0 := by omega
  have some_anchor : (A.filter (x ∈ ·)).Nonempty := card_pos.mp (by omega)
  obtain ⟨B0,hB0⟩ := some_anchor
  let used := A.biUnion (fun B => B \ W)
  have used_cap : used.card ≤ 6 := by
    change (A.biUnion (fun B => B \ W)).card ≤ 6
    have h := card_biUnion_le (s := A) (t := fun B => B \ W)
    have e : (∑ B ∈ A, (B \ W).card) = 6 := by
      calc
        _ = ∑ _B ∈ A, 2 := by
          apply sum_congr rfl
          intro B hb
          obtain ⟨hf,hwb⟩ := mem_filter.mp hb
          rw [card_sdiff_of_subset hwb,sz B hf,hw]
        _ = _ := by simp [A,throughFive,sat,Nat.mul_comm]
    omega
  have union_cap : (W ∪ used).card ≤ 11 := by
    have h := card_union_le (s := W) (t := used)
    omega
  obtain ⟨y,hy⟩ := card_pos.mp (by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega : 0 < ((univ : Points) \ (W ∪ used)).card)
  have hy' := (mem_sdiff.mp hy).2
  have hyw : y ∉ W := fun h => hy' (mem_union_left _ h)
  have avoids (B : Points) (hb : B ∈ A) : y ∉ B := fun h =>
    hy' (mem_union_right _ (mem_biUnion.mpr ⟨B,hb,mem_sdiff.mpr ⟨h,hyw⟩⟩))
  have xy : x ≠ y := fun h => avoids B0 (mem_filter.mp hB0).1 (h ▸ (mem_filter.mp hB0).2)
  have hxpair : Disjoint ({x,y} : Points) W := by
    simp [disjoint_left,mem_insert,hx,hyw]
  let P := throughFive F {x,y}
  have total : (∑ B ∈ P, (W ∩ B).card) = 25 := by
    have c : ({x,y} : Points).card = 2 := card_pair xy
    simpa [P,hw,c,multiplicity] using through_moment F W {x,y} 1 sz bal hxpair (by rw [c])
  have even : (∑ B ∈ P, (W ∩ B).card) = 2 * (∑ B ∈ P, (W ∩ B).card / 2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro B hb
    obtain ⟨hf,hxy⟩ := mem_filter.mp hb
    have hxb : x ∈ B := hxy (mem_insert_self _ _)
    have hyb : y ∈ B := hxy (by simp)
    have h3 : (W ∩ B).card ≠ 3 := fun he => notMem_empty B
      ((card_eq_zero.mp no3) ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨hf,singleton_subset_iff.mpr hxb⟩,he⟩)
    have h5 : (W ∩ B).card ≠ 5 := fun he => avoids B
      (by change B ∈ throughFive F W; rw [← full_five F W hw]; exact mem_filter.mpr ⟨hf,he⟩) hyb
    have up := (card_le_card (inter_subset_left (s₁ := W) (s₂ := B))).trans_eq hw
    obtain ⟨h1,h4⟩ := no14 B hf
    omega
  omega

theorem saturated_five_disjoint_extras (F : Finset Points) (W : Points)
    (sz : ∀ B ∈ F, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hw : W.card = 5) (sat : (F.filter (W ⊆ ·)).card = 3) :
    ∀ B ∈ F, ∀ C ∈ F, B ≠ C → W ⊆ B → W ⊆ C → Disjoint (B \ W) (C \ W) := by
  intro B hb C hc ne hwb hwc
  apply disjoint_left.mpr
  intro x hbx hcx
  obtain ⟨hxB,hxW⟩ := mem_sdiff.mp hbx
  have h1 := saturated_five_outside_degree F W x sz bal hw sat hxW
  have sub : ({B,C} : Finset Points) ⊆ (F.filter (W ⊆ ·)).filter (x ∈ ·) := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hb,hwb⟩,hxB⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨hc,hwc⟩,(mem_sdiff.mp hcx).1⟩⟩
  have h2 := card_le_card sub
  rw [card_pair ne] at h2
  omega

theorem doubled_six_no_five_overlap (F : Finset Points) (S B : Points)
    (sz : ∀ C ∈ F, C.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (F.filter (T ⊆ ·)).card = 5)
    (hs : S.card = 6) (sat : (F.filter (S ⊆ ·)).card = 2) (hb : B ∈ F) : (S ∩ B).card ≠ 5 := by
  intro h5
  let W := S ∩ B
  let A := F.filter (S ⊆ ·)
  let C := F.filter (W ⊆ ·)
  have bC : B ∈ C := mem_filter.mpr ⟨hb,inter_subset_right⟩
  have bNA : B ∉ A := by
    intro hh
    have full := (mem_filter.mp hh).2
    rw [inter_eq_left.mpr full,hs] at h5
    omega
  have aSub : A ⊆ C := by
    intro K hk
    obtain ⟨hf,hsk⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hf,inter_subset_left.trans hsk⟩
  have satW : C.card = 3 := by
    have contains : insert B A ⊆ C := insert_subset_iff.mpr ⟨bC,aSub⟩
    have lower := card_le_card contains
    rw [card_insert_of_notMem bNA] at lower
    have upper := five_set_count_le_three F W sz bal h5
    change C.card ≤ 3 at upper
    change A.card = 2 at sat
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [card_sdiff_of_subset inter_subset_left,hs,h5]; decide :
    0 < (S \ W).card)
  obtain ⟨hxS,hxW⟩ := mem_sdiff.mp hx
  have sub : A ⊆ C.filter (x ∈ ·) := fun K hk =>
    mem_filter.mpr ⟨aSub hk,(mem_filter.mp hk).2 hxS⟩
  have h2 := card_le_card sub
  have h1 := saturated_five_outside_degree F W x sz bal h5 satW hxW
  change A.card = 2 at sat
  change (C.filter (x ∈ ·)).card ≤ 1 at h1
  omega

end Design16.FourthOrder

#print axioms Design16.FourthOrder.saturated_five_outside_degree
#print axioms Design16.FourthOrder.saturated_five_disjoint_extras
#print axioms Design16.FourthOrder.doubled_six_no_five_overlap
