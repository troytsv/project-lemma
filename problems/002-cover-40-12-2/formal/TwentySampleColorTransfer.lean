import TwentySampleColorTree
import TwentySampleNumericTriple
import TwentySampleNumericDomain

namespace CoverForty.TwentySample
open Finset Incidence SmallCore BranchPrice GradedPrice

def rowTest (L : List Nat) : Bool := numericPrefixCheck L && numericTripleCheck L

theorem sample_fits_tree {d : Nat} {R : Fin 5 → Nat} {M : Prefix}
    (model : SampleModel d R M) (base : List Nat) (F : Finset Nat)
    (inside : rowsOfMasks base + F.val.map maskRow ≤ M)
    (lowBase : ∀ a ∈ base, a < 2^15) (lowExtra : ∀ a ∈ F, a < 2^15) :
    ColorTree.Fits rowTest base F := by
  intro L no sub
  let T : Finset Nat := ⟨(L : Multiset Nat),no⟩
  have le : T ⊆ F := fun x hx => sub x hx
  have mapped := Multiset.map_le_map (f := maskRow) (Finset.val_le_iff.mpr le)
  have part : rowsOfMasks (L ++ base) ≤ M := by
    apply le_trans _ inside
    simp only [rowsOfMasks, List.map_append, ← Multiset.coe_add]
    rw [add_comm]
    exact add_le_add_right mapped _
  apply Bool.and_eq_true_iff.mpr
  exact ⟨numericPrefixCheck_of_sample model part, numericTripleCheck_of_sample model part
    (fun a ha => (List.mem_append.mp ha).elim (fun h => lowExtra _ (sub a h)) (lowBase a))⟩

def rankFourCodes := chooseMasks (List.finRange 15) 4

private theorem rankFour_bounded : ∀ r ∈ rankFourCodes, r < 2^15 := by decide +kernel

theorem rankFourCodes_bounded : ∀ r ∈ rankFourCodes, r < 2^15 := rankFour_bounded

theorem no_sample_of_tree {d : Nat} (ds : d ∈ ([2,3,4] : List Nat)) {R : Fin 5 → Nat}
    (layout : R ∈ layouts d) {tree : ColorTree.Tree}
    (small : ∀ m ∈ numericFixedCodes d R, m < 2^15)
    (cert : ColorTree.check rowTest (15-d) (numericFixedCodes d R)
      (rankFourCodes.filter (fun m => !(numericFixedCodes d R).contains m)) tree = true) :
    ∀ M, ¬ SampleModel d R M := by
  intro M model
  obtain ⟨S,size,domain,_,extras,exactRows⟩ := numeric_domain ds layout model
  have smallS (x) (hx : x ∈ S) := rankFour_bounded x (List.mem_toFinset.mp (domain hx))
  apply ColorTree.sound _ _ _ _ _ cert S size _ (sample_fits_tree model _ S (le_of_eq exactRows.symm) small smallS)
  intro x hx
  apply List.mem_filter.mpr
  refine ⟨List.mem_toFinset.mp (domain hx),?_⟩
  suffices x ∉ numericFixedCodes d R by simpa using this
  intro h
  have present : maskRow x ∈ rowsOfMasks (numericFixedCodes d R) := by
    change maskRow x ∈ ((numericFixedCodes d R).map maskRow : List Mask)
    exact List.mem_map_of_mem h
  rw [rowsOfMasks_numericFixedCodes] at present
  obtain ⟨j,eq⟩ := mem_fixedPrefix (Multiset.mem_toFinset.mpr present)
  exact extras x hx j eq

#print axioms no_sample_of_tree

def EmptyPacking (k : Nat) (base pool : List Nat) : Prop :=
  ∀ S : Finset Nat, S.card = k → (∀ x ∈ S, x ∈ pool) → ColorTree.Fits rowTest base S → False

theorem no_layout_of_empty {d : Nat} (ds : d ∈ ([2,3,4] : List Nat)) {R : Fin 5 → Nat}
    (layout : R ∈ layouts d) (pool : List Nat)
    (domainPool : ∀ m ∈ rankFourCodes, m ∉ numericFixedCodes d R →
      (∀ b ∈ numericFixedCodes d R, m &&& b ≠ 0) → m ∈ pool)
    (small : ∀ m ∈ numericFixedCodes d R, m < 2^15)
    (empty : EmptyPacking (15-d) (numericFixedCodes d R) pool) :
    ∀ M, ¬ SampleModel d R M := by
  intro M model
  obtain ⟨S,size,domain,_,extras,eq⟩ := numeric_domain ds layout model
  apply empty S size _
    (sample_fits_tree model _ S eq.symm.le small (fun x h => rankFour_bounded x (List.mem_toFinset.mp (domain h))))
  intro m hm
  have fixed (b) (hb : b ∈ numericFixedCodes d R) : maskRow b ∈ rowsOfMasks (numericFixedCodes d R) :=
    List.mem_map_of_mem hb
  apply domainPool m (List.mem_toFinset.mp (domain hm))
  · intro h
    have hit := fixed m h
    rw [rowsOfMasks_numericFixedCodes] at hit
    obtain ⟨j,e⟩ := mem_fixedPrefix (Multiset.mem_toFinset.mpr hit)
    exact extras m hm j e
  · intro b hb em
    have fm : maskRow m ∈ M.toFinset := by
      rw [eq, Multiset.mem_toFinset,Multiset.mem_add]
      exact Or.inr (Multiset.mem_map.mpr ⟨m,hm,rfl⟩)
    have fb : maskRow b ∈ M.toFinset := by
      rw [eq, Multiset.mem_toFinset,Multiset.mem_add]
      exact Or.inl (fixed b hb)
    have inter := model.2.1.2.1 _ fm _ fb
    rw [← maskRow_and,em,maskRow_zero] at inter
    exact not_nonempty_empty inter

theorem no_layout_of_tree {d : Nat} (ds : d ∈ ([2,3,4] : List Nat)) {R : Fin 5 → Nat}
    (layout : R ∈ layouts d) (pool : List Nat) (tree : ColorTree.Tree)
    (domainPool : ∀ m ∈ rankFourCodes, m ∉ numericFixedCodes d R →
      (∀ b ∈ numericFixedCodes d R, m &&& b ≠ 0) → m ∈ pool)
    (small : ∀ m ∈ numericFixedCodes d R, m < 2^15)
    (checked : ColorTree.check rowTest (15-d) (numericFixedCodes d R) pool tree = true) :
    ∀ M, ¬ SampleModel d R M :=
  no_layout_of_empty ds layout pool domainPool small (ColorTree.sound _ _ _ _ _ checked)

/-- Restrict a sample in the first four-double marking to completions containing
a specified extra row. The externally supplied domain must include every extra
four-set meeting all fixed rows. -/
theorem no_root_of_empty {r : Nat} (smallR : r < 2^15) (fresh : extra firstFour (maskRow r))
    (pool : List Nat)
    (domainPool : ∀ m ∈ rankFourCodes, m ≠ r → m ∉ numericFixedCodes 4 firstFour →
      (∀ b ∈ numericFixedCodes 4 firstFour, m &&& b ≠ 0) → m ∈ pool)
    (empty : EmptyPacking 10 (r :: numericFixedCodes 4 firstFour) pool)
    {M : Prefix} (model : SampleModel 4 firstFour M) : maskRow r ∉ M.toFinset := by
  intro present
  obtain ⟨S,card,domain,_,extras,eq⟩ := numeric_domain (d := 4) (by decide)
    (R := firstFour) (by decide +kernel) model
  let base := numericFixedCodes 4 firstFour
  have smallS (m) (hm : m ∈ S) := rankFour_bounded m (List.mem_toFinset.mp (domain hm))
  have avoid (m) (hm : m ∈ S) : m ∉ base := by
    intro h
    have hb : maskRow m ∈ rowsOfMasks base := List.mem_map_of_mem h
    rw [rowsOfMasks_numericFixedCodes] at hb
    obtain ⟨j,e⟩ := mem_fixedPrefix (Multiset.mem_toFinset.mpr hb)
    exact extras m hm j e
  have rS : r ∈ S := by
    rw [eq,Multiset.mem_toFinset,Multiset.mem_add] at present
    rcases present with h|h
    · rw [rowsOfMasks_numericFixedCodes] at h
      obtain ⟨j,e⟩ := mem_fixedPrefix (Multiset.mem_toFinset.mpr h)
      exact False.elim (fresh j e)
    · obtain ⟨m,hm,same⟩ := Multiset.mem_map.mp h
      exact FivePacking.mask_injective (smallS m hm) smallR same ▸ hm
  have decomp : rowsOfMasks (r :: base) + (S.erase r).val.map maskRow = M := by
    rw [eq]
    change (maskRow r ::ₘ rowsOfMasks base) + _ = rowsOfMasks base + _
    have restore : r ::ₘ (S.erase r).val = S.val := by
      rw [Finset.erase_val,Multiset.cons_erase rS]
    have mapped := congrArg (Multiset.map maskRow) restore
    rw [Multiset.map_cons] at mapped
    rw [Multiset.cons_add,add_comm (rowsOfMasks base),← Multiset.cons_add,mapped,add_comm]
  have low : ∀ a ∈ r :: base, a < 2^15 := by
    intro a ha
    rcases List.mem_cons.mp ha with e|h
    · exact e ▸ smallR
    · exact (by decide +kernel : ∀ a ∈ numericFixedCodes 4 firstFour, a < 2^15) a h
  apply empty (S.erase r) _ _
    (sample_fits_tree model _ _ decomp.le low (fun _ h => smallS _ (mem_erase.mp h).2))
  · have size := card_erase_add_one rS
    omega
  · intro m hm
    obtain ⟨ne,mem⟩ := mem_erase.mp hm
    apply domainPool m (List.mem_toFinset.mp (domain mem)) ne (avoid _ mem)
    intro b hb em
    have fm : maskRow m ∈ M.toFinset := by
      rw [eq, Multiset.mem_toFinset,Multiset.mem_add]
      exact Or.inr (Multiset.mem_map.mpr ⟨m,mem,rfl⟩)
    have fb : maskRow b ∈ M.toFinset := by
      rw [eq, Multiset.mem_toFinset,Multiset.mem_add]
      exact Or.inl (List.mem_map_of_mem hb)
    have inter := model.2.1.2.1 _ fm _ fb
    rw [← maskRow_and,em,maskRow_zero] at inter
    exact not_nonempty_empty inter

theorem no_root_of_tree {r : Nat} (smallR : r < 2^15) (fresh : extra firstFour (maskRow r))
    (pool : List Nat) (tree : ColorTree.Tree)
    (domainPool : ∀ m ∈ rankFourCodes, m ≠ r → m ∉ numericFixedCodes 4 firstFour →
      (∀ b ∈ numericFixedCodes 4 firstFour, m &&& b ≠ 0) → m ∈ pool)
    (checked : ColorTree.check rowTest 10 (r :: numericFixedCodes 4 firstFour) pool tree = true)
    {M : Prefix} (model : SampleModel 4 firstFour M) : maskRow r ∉ M.toFinset :=
  no_root_of_empty smallR fresh pool domainPool (ColorTree.sound _ _ _ _ _ checked) model

#print axioms no_layout_of_tree
#print axioms no_root_of_tree
end CoverForty.TwentySample
