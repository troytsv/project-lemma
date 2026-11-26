import TwentySampleNumeric
import TwentySamplePool
import FivePackingConflict

namespace CoverForty.TwentySample
open Finset Incidence SmallCore BranchPrice GradedPrice

private def differing (r s : ℕ) : Option Block :=
  (List.finRange 15).find? (fun i => r.testBit i.val && !s.testBit i.val)

private def numericCommon (rows : List ℕ) (s : ℕ) : ℕ :=
  (rows.filter (fun t => s &&& t == s)).length

private def tripleColumns (rows : List ℕ) (r s : ℕ) : Bool :=
  if maskRank r == 4 && maskRank s == 4 then
    match differing r s, differing s r with
    | some a, some b =>
      let twice := 2 * numericCommon rows (r &&& s)
      decide (numericLoad rows a + twice ≤ 8) &&
        decide (numericLoad rows b + twice ≤ 8) &&
        rows.all (fun t => !(t.testBit a.val && t.testBit b.val))
    | _, _ => true
  else true

/-- The partner scan operates on distinct numerical types. Column and common
loads preserve physical multiplicity. -/
def numericTripleCheck (rows : List ℕ) : Bool :=
  let types := rows.eraseDups
  types.all (fun r =>
    match types.filter (fun s => maskRank (r &&& s) == 3) with
    | [] => true
    | s :: others => others.all (· == s) && tripleColumns rows r s)

private theorem numericLoad_eq (rows : List ℕ) (i : Block) :
    numericLoad rows i = prefixLoad (rowsOfMasks rows) i := by
  induction rows with
  | nil => simp [numericLoad,prefixLoad,rowsOfMasks]
  | cons r rows ih =>
    unfold numericLoad prefixLoad rowsOfMasks at ih
    cases bit : r.testBit i.val <;>
      simp [numericLoad,prefixLoad,rowsOfMasks,bitUse,bit] at ih ⊢ <;> omega

private theorem numericCommon_le (rows : List ℕ) (s : ℕ) :
    numericCommon rows s ≤ commonLoad (rowsOfMasks rows) (maskRow s) := by
  induction rows with
  | nil => simp [numericCommon,commonLoad,rowsOfMasks]
  | cons r rows ih =>
    by_cases hr : s &&& r = s
    · have hs := maskRow_subset hr
      simp [numericCommon,commonLoad,rowsOfMasks,hr,hs] at ih ⊢
      omega
    · by_cases hs : maskRow s ⊆ maskRow r <;>
        simp [numericCommon,commonLoad,rowsOfMasks,hr,hs] at ih ⊢ <;> omega

private theorem present {rows : List ℕ} {a : ℕ} (ha : a ∈ rows) :
    maskRow a ∈ (rowsOfMasks rows).toFinset := by
  simpa [rowsOfMasks] using List.mem_map_of_mem (f := maskRow) ha

private theorem tripleColumns_of_fit {rows : List ℕ} (fit : TripleFit (rowsOfMasks rows))
    {r s : ℕ} (hr : r ∈ rows) (hs : s ∈ rows) (hit : maskRank (r &&& s) = 3) :
    tripleColumns rows r s = true := by
  unfold tripleColumns
  split
  next ranks =>
    obtain ⟨r4,s4⟩ := Bool.and_eq_true_iff.mp ranks
    have r4 := beq_iff_eq.mp r4
    have s4 := beq_iff_eq.mp s4
    split
    next a b ab ba =>
      unfold differing at ab ba
      have getA : (r.testBit a.val && !s.testBit a.val) = true := List.find?_some (p := fun i : Block => r.testBit i.val && !s.testBit i.val) ab
      have getB : (s.testBit b.val && !r.testBit b.val) = true := List.find?_some (p := fun i : Block => s.testBit i.val && !r.testBit i.val) ba
      have da := Bool.and_eq_true_iff.mp getA
      have db := Bool.and_eq_true_iff.mp getB
      have ar := (mem_maskRow r a).mpr da.1
      have bs := (mem_maskRow s b).mpr db.1
      have bitA : s.testBit a.val = false := by simpa using da.2
      have bitB : r.testBit b.val = false := by simpa using db.2
      have as' : a ∉ maskRow s := by simp [bitA]
      have br : b ∉ maskRow r := by simp [bitB]
      have ne : a ≠ b := fun eq => br (eq ▸ ar)
      let S := maskRow (r &&& s)
      have three : S.card = 3 := (maskRank_eq _).symm.trans hit
      have both : S = maskRow r ∩ maskRow s := maskRow_and ..
      have ea : (maskRow r).erase a = S := by
        apply (eq_of_subset_of_card_le ?_ ?_).symm
        · intro i hi
          have t := mem_inter.mp (both ▸ hi)
          exact mem_erase.mpr ⟨fun e => as' (e ▸ t.2), t.1⟩
        · rw [card_erase_of_mem ar,← maskRank_eq,r4,three]
      have eb : (maskRow s).erase b = S := by
        apply (eq_of_subset_of_card_le ?_ ?_).symm
        · intro i hi
          have t := mem_inter.mp (both ▸ hi)
          exact mem_erase.mpr ⟨fun e => br (e ▸ t.1), t.2⟩
        · rw [card_erase_of_mem bs,← maskRank_eq,s4,three]
      obtain ⟨avoids,la,lb⟩ := fit _ (present hr) _ (present hs) _ ar _ bs ne
        (ea.trans eb.symm) (ea.symm ▸ three)
      have common := numericCommon_le rows (r &&& s)
      change numericCommon rows (r &&& s) ≤ commonLoad _ S at common
      rw [ea] at la lb
      have na : numericLoad rows a + 2 * numericCommon rows (r &&& s) ≤ 8 := by
        rw [numericLoad_eq]
        omega
      have nb : numericLoad rows b + 2 * numericCommon rows (r &&& s) ≤ 8 := by
        rw [numericLoad_eq]
        omega
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true na,decide_eq_true nb⟩,List.all_eq_true.mpr ?_⟩
      intro t ht
      rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp h
      exact avoids _ (present ht) ((mem_maskRow t a).mpr i) ((mem_maskRow t b).mpr j)
    next => rfl
  next => rfl

theorem numericTripleCheck_of_fit {rows : List ℕ} (bounded : ∀ r ∈ rows, r < 2^15)
    (good : PrefixGood (rowsOfMasks rows)) (fit : TripleFit (rowsOfMasks rows)) :
    numericTripleCheck rows = true := by
  apply List.all_eq_true.mpr
  intro r hr
  have hr' : r ∈ rows := List.mem_eraseDups.mp hr
  split
  next => rfl
  next s others eq =>
    have gets (t : ℕ) (ht : t ∈ s :: others) :
        t ∈ rows ∧ maskRank (r &&& t) = 3 := by
      rw [← eq] at ht
      obtain ⟨live,hit⟩ := List.mem_filter.mp ht
      exact ⟨List.mem_eraseDups.mp live,beq_iff_eq.mp hit⟩
    obtain ⟨hs,hit⟩ := gets s (by simp)
    refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, tripleColumns_of_fit fit hr' hs hit⟩
    intro t ht
    obtain ⟨ht',hits⟩ := gets t (List.mem_cons_of_mem _ ht)
    rw [maskRank_eq,maskRow_and] at hit hits
    exact beq_iff_eq.mpr (FivePacking.mask_injective (bounded _ ht') (bounded _ hs)
      (good.2.2.1 _ (present hr') _ (present ht') _ (present hs) hits hit))

theorem numericTripleCheck_of_sample {d : ℕ} {R : Fin 5 → ℕ} {M : Prefix}
    (model : SampleModel d R M) {rows : List ℕ} (inside : rowsOfMasks rows ≤ M)
    (bounded : ∀ r ∈ rows, r < 2^15) : numericTripleCheck rows = true :=
  numericTripleCheck_of_fit bounded (prefixGood_mono model.2.1 inside)
    (tripleFit_mono model.2.2.1 inside)

example : numericTripleCheck [15,15,23] = true := by decide +kernel
example : numericTripleCheck [15,23,39] = false := by decide +kernel
example : numericTripleCheck [15,23,57] = false := by decide +kernel
example : numericTripleCheck [15,15,23,23] = false := by decide +kernel

#print axioms numericTripleCheck_of_fit
#print axioms numericTripleCheck_of_sample
end CoverForty.TwentySample
