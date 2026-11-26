import TwentySample

/-! A finite necessary problem on twenty rows, shared by every surviving marking. -/
namespace CoverForty.TwentySample
open Finset Incidence SmallCore CoreExtend

def marked (d : ℕ) (j : Fin 5) : Prop :=
  if d = 2 then j.val < 2 else if d = 3 then 2 ≤ j.val else j ≠ 4

instance (d) : DecidablePred (marked d) := fun j => by unfold marked; infer_instance

def layouts (d : ℕ) := if d = 4 then PublicationSpec.fourMarkedLayouts.drop 2
  else PublicationSpec.fiveRowLayouts.drop 2

def SampleModel (d : Nat) (R : Fin 5 → ℕ) (M : Prefix) : Prop :=
  M.card = 20 ∧ PrefixGood M ∧ TripleFit M ∧ (∀ T ∈ M.toFinset, T.card = 4) ∧
  (∀ j, M.count (BranchPrice.maskRow (R j)) = if marked d j then 2 else 1) ∧
  ∀ T ∈ M.toFinset, (∀ j, T ≠ BranchPrice.maskRow (R j)) → M.count T = 1

private theorem count_rows (B : Blocks) (P : Finset Point) (T : Mask) :
    (prefixRows B P).count T = (P.filter (fun x => row B x = T)).card := by
  rw [prefixRows,Multiset.count_map]
  simp only [eq_comm (a := T)]
  rfl

private theorem doubles_at (B : Blocks) (τ : Equiv.Perm Block) (x : Point) :
    row (relabel B τ) x ∈ ElevenCore.doubledTypes (relabel B τ) ↔ row B x ∈ ElevenCore.doubledTypes B := by
  simp only [ElevenCore.mem_doubledTypes,relabel_row,card_map,Finset.map_inj]

private theorem of_marked {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    {d : ℕ} (ds : d ∈ ([2,3,4] : List Nat)) (hcount : (ElevenCore.doubledTypes B).card = d)
    {R : Fin 5 → ℕ} (mem : R ∈ layouts d) (p : Fin 5 → Point)
    (align : ∀ j, row B (p j) = BranchPrice.maskRow (R j))
    (copies : ∀ j, row B (p j) ∈ ElevenCore.doubledTypes B ↔ marked d j) :
    ∃ M, SampleModel d R M := by
  classical
  let A := fun j => BranchPrice.maskRow (R j)
  let D := ElevenCore.doubledTypes B
  let J := (univ : Finset (Fin 5)).filter (marked d)
  have listed : R ∈ PublicationSpec.fourMarkedLayouts.drop 2 ++ PublicationSpec.fiveRowLayouts.drop 2 := by
    unfold layouts at mem
    split at mem
    · exact List.mem_append_left _ mem
    · exact List.mem_append_right _ mem
  obtain ⟨shape,inj⟩ := (show ∀ r ∈ PublicationSpec.fourMarkedLayouts.drop 2 ++ PublicationSpec.fiveRowLayouts.drop 2,
      (∀ j, (BranchPrice.maskRow (r j)).card = 4) ∧ Function.Injective (fun j => BranchPrice.maskRow (r j))
      by decide +kernel) R listed
  have all : J.image A = D := by
    apply eq_of_subset_of_card_le
    · intro T h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      change BranchPrice.maskRow (R j) ∈ ElevenCore.doubledTypes B
      rw [← align]
      exact (copies j).mpr (mem_filter.mp hj).2
    · rw [card_image_of_injective _ inj,hcount]
      obtain rfl | rfl | rfl := (by simpa using ds : d = 2 ∨ d = 3 ∨ d = 4)
      all_goals decide +kernel
  obtain ⟨P,sub,size,keep,good,light⟩ := twenty_with_five full cov A shape
  let M := prefixRows B P
  have physical {T : Mask} (ht : T ∈ M.toFinset) : ∃ x ∈ P, row B x = T := by
    simpa only [M,prefixRows,Multiset.mem_toFinset,Multiset.mem_map,mem_val] using ht
  have cap (i : Block) := (full i).le
  have bound (j : Fin 5) : (P.filter fun x => row B x = A j).card ≤ 2 := by
    have up := multiplicity_le_two cap cov (p j) (by exact (congrArg Finset.card (align j)).trans (shape j))
    rw [align] at up
    exact (card_le_card (filter_subset_filter _ (subset_univ P))).trans up
  refine ⟨M,by simpa [M,prefixRows] using size,good,light,?_,?_,?_⟩
  · intro T ht
    obtain ⟨x,hx,rfl⟩ := physical ht
    exact (mem_filter.mp (sub hx)).2
  · intro j
    change (prefixRows B P).count (A j) = _
    rw [count_rows]
    let F := P.filter fun x => row B x = A j
    have one : 0 < F.card := card_pos.mpr ⟨p j,mem_filter.mpr ⟨keep j _ (align j),align j⟩⟩
    have two : 1 < F.card ↔ marked d j := by
      constructor
      · intro big
        obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp big
        apply (copies j).mp
        rw [align]
        exact ElevenCore.mem_doubledTypes.mpr ⟨shape j,x,y,ne,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩
      · intro mark
        obtain ⟨_,x,y,ne,hx,hy⟩ := ElevenCore.mem_doubledTypes.mp ((copies j).mpr mark)
        have ex := hx.trans (align j)
        have ey := hy.trans (align j)
        exact one_lt_card.mpr ⟨x,mem_filter.mpr ⟨keep j x ex,ex⟩,y,mem_filter.mpr ⟨keep j y ey,ey⟩,ne⟩
    have up : F.card ≤ 2 := bound j
    change F.card = _
    split_ifs with m
    · have := two.mpr m
      omega
    · have := mt two.mp m
      omega
  · intro T ht outside
    obtain ⟨x,hx,eq⟩ := physical ht
    change (prefixRows B P).count T = 1
    rw [count_rows]
    apply Nat.le_antisymm
    · apply card_le_one.mpr
      intro a ha b hb
      by_contra ne
      have rk : T.card = 4 := eq ▸ (mem_filter.mp (sub hx)).2
      have hd : T ∈ D := ElevenCore.mem_doubledTypes.mpr ⟨rk,a,b,ne,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩
      obtain ⟨j,_,same⟩ := mem_image.mp (all.symm ▸ hd : T ∈ J.image A)
      exact outside j same.symm
    · exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,eq⟩⟩

theorem unrestricted_sample (h : PublicationSpec.pairCover 40 12 15) :
    ∃ d ∈ ([2,3,4] : List ℕ), ∃ R ∈ layouts d, ∃ M, SampleModel d R M := by
  obtain ⟨B,full,cov⟩ := (feasible_iff_exact (by decide : 12 ≤ 40)).mp h
  obtain ⟨ds,R,mem,τ,p,align,copies⟩ := sixteen_layout_contract full cov
  refine ⟨_,ds,R,mem,of_marked (fun i => full (τ.symm i)) (relabel_cov cov τ) ds
    (relabel_doubled_card B τ) mem p (fun j => (relabel_row B τ _).trans (align j))
    (fun j => (doubles_at B τ (p j)).trans (copies j))⟩

#print axioms unrestricted_sample
end CoverForty.TwentySample
