import SteinerThreshold

/-!
Same eight labels, ten fixed blocks, two choices of an eleventh block.
The positive witness uses the fourteen quadruples of the binary system.
The adverse witness checks just one anchor, one edge and possible fourth
points. None of the finite tests enumerates candidate designs.
-/

namespace SimpleLeave.EightLabels
open Finset

def points : Finset ℕ := range 8
def common : Family ℕ :=
  {{0,1,6,7}, {0,2,5,7}, {0,3,4,7}, {0,3,5,6}, {1,2,5,6},
   {1,3,4,6}, {1,3,5,7}, {2,3,4,5}, {2,3,6,7}, {4,5,6,7}}
def good : Family ℕ := insert {0,2,4,6} common
def bad : Family ℕ := insert {0,1,2,4} common
def extras : Family ℕ := {{0,1,2,3}, {0,1,4,5}, {1,2,4,7}}
def full : Family ℕ := extras ∪ good
def near : Family ℕ := insert {0,1,2,3} good

abbrev Input (P : Family ℕ) (m : ℕ) : Prop :=
  P ⊆ points.powersetCard 4 ∧ (∀ T ∈ points.powersetCard 3, load P T ≤ 1) ∧
  P.card + m = points.card.choose 3 / (4 : ℕ).choose 3

theorem admissible : ∀ i : ℕ, i < 3 →
    (4 - i).choose (3 - i) ∣ (points.card - i).choose (3 - i) := by
  intro i hi
  have cases_i : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases_i with rfl | rfl | rfl <;> decide

private theorem fours {P : Family ℕ}
    (h : ∀ B ∈ P, B ⊆ points ∧ B.card = 4) : P ⊆ points.powersetCard 4 :=
  fun B hB => mem_powersetCard.mpr (h B hB)

private theorem complete : Retains points 3 4 good full := by
  have legal : full ⊆ points.powersetCard 4 := fours (by decide)
  have meet : ∀ B ∈ full, ∀ R ∈ full, B ≠ R → (B ∩ R).card < 3 := by decide
  have pack := packing_by_overlap points meet
  have volume : (full.card + 0) * (4 : ℕ).choose 3 = points.card.choose 3 := by decide
  have none : uncovered points 3 full = ∅ := by
    apply card_eq_zero.mp
    rw [uncovered_size (m := 0) legal pack (by decide) volume, Nat.zero_mul]
  refine ⟨subset_union_right, legal, ?_⟩
  intro T hT
  have upper := pack T hT
  have nz : load full T ≠ 0 := by
    intro h
    have mem : T ∈ uncovered points 3 full := mem_filter.mpr ⟨hT, h⟩
    rw [none] at mem
    exact notMem_empty _ mem
  omega

private theorem inside {P : Family ℕ} {m : ℕ} (h : P ⊆ full)
    (count : P.card + m = points.card.choose 3 / (4 : ℕ).choose 3) : Input P m := by
  refine ⟨h.trans complete.2.1, ?_, count⟩
  intro T hT
  have sub : P.filter (fun B => T ⊆ B) ⊆ full.filter (fun B => T ⊆ B) := by
    intro B hB
    obtain ⟨b, tb⟩ := mem_filter.mp hB
    exact mem_filter.mpr ⟨h b, tb⟩
  exact (card_le_card sub).trans (complete.2.2 T hT).le

/-- First check the strict neighbor, two missing blocks at strength three. -/
theorem two_missing :
    Input near 2 ∧ Retains points 3 4 near full ∧
    ∀ D, Retains points 3 4 near D → D = full := by
  have sub : near ⊆ full := insert_subset_iff.mpr
    ⟨mem_union_left _ (show ({0,1,2,3} : Finset ℕ) ∈ extras by decide), complete.1⟩
  have ok : Input near 2 := inside sub (by decide)
  have r : Retains points 3 4 near full := ⟨sub, complete.2⟩
  obtain ⟨_, _, unq⟩ := (steiner_extension points 3 4 2 near (by decide) (by decide)
    admissible ok.1 ok.2.1 ok.2.2).1
  exact ⟨ok, r, fun D h => (unq D h).trans (unq full r).symm⟩

/-- There are exactly the three displayed new blocks. The checks follow
from the concrete completion. The reverse direction gives rigidity. -/
theorem three_pass :
    Input good 3 ∧ PairRepairs points 3 4 good ∧ Retains points 3 4 good full ∧
    full \ good = extras ∧ ∀ D, Retains points 3 4 good D → D = full := by
  have ok : Input good 3 := inside complete.1 (by decide)
  have result := steiner_threshold points 3 4 good (by decide) (by decide)
    admissible ok.1 ok.2.1 ok.2.2
  have pass : PairRepairs points 3 4 good := result.1.mp ⟨full, complete⟩
  obtain ⟨_, _, unq⟩ := result.2.1.mpr pass
  have fresh : ∀ B ∈ extras, B ∉ good := by decide
  have dis : Disjoint extras good := disjoint_left.mpr (fun B h => fresh B h)
  exact ⟨ok, pass, complete, union_sdiff_cancel_right dis,
    fun D h => (unq D h).trans (unq full complete).symm⟩

def root : Finset ℕ := {0}
def missingPair : Finset ℕ := {1,3}

/-- At 0 the pair 13 is missing. Every possible extra x would repeat a
used pair 1x or 3x in that link. This refutes the test on the actual P. -/
theorem trapped : ¬ PairRepairs points 3 4 bad := by
  intro tests
  obtain ⟨F, _, fit, hit⟩ := tests root (by decide) (by decide) (by decide)
  have miss : load bad (root ∪ missingPair) = 0 := by decide
  have one := hit missingPair (by decide) (by decide)
  rw [ite_eq_left miss] at one
  obtain ⟨B, hB, hpair⟩ := load_pos.mp (show 0 < load F missingPair by omega)
  obtain ⟨sub, _, size⟩ := fit B hB
  have small : (root ∪ missingPair).card = 3 := by decide
  obtain ⟨x, hx, outside⟩ := exists_mem_notMem_of_card_lt_card
    (show (root ∪ missingPair).card < B.card by omega)
  have block : ∀ y ∈ points, y ∉ root ∪ missingPair →
      0 < load bad (root ∪ {1, y}) ∨ 0 < load bad (root ∪ {3, y}) := by decide
  obtain ⟨u, hu, used⟩ : ∃ u ∈ missingPair, 0 < load bad (root ∪ {u, x}) := by
    rcases block x (sub hx) outside with h | h
    · exact ⟨1, by decide, h⟩
    · exact ⟨3, by decide, h⟩
  have far : x ∉ missingPair := fun h => outside (mem_union_right _ h)
  have ne : u ≠ x := fun eq => far (eq ▸ hu)
  have free : ({u, x} : Finset ℕ) ⊆ points \ root := by
    have ux : missingPair ⊆ points \ root := by decide
    have xx : x ∈ points \ root :=
      mem_sdiff.mpr ⟨sub hx, fun h => outside (mem_union_left _ h)⟩
    exact insert_subset_iff.mpr ⟨ux hu, singleton_subset_iff.mpr xx⟩
  have hux : ({u, x} : Finset ℕ) ⊆ B :=
    insert_subset_iff.mpr ⟨hpair hu, singleton_subset_iff.mpr hx⟩
  have pos : 0 < load F {u, x} := load_pos.mpr ⟨B, hB, hux⟩
  have zero := hit _ free (card_pair_eq_two_iff.mpr ne)
  rw [ite_eq_right (Nat.ne_of_gt used)] at zero
  omega

/-- The same admissible order and deficit as three_pass. The changed old
block is compulsory. No retaining completion exists. -/
theorem three_fail :
    Input bad 3 ∧ ¬ PairRepairs points 3 4 bad ∧ ¬ ∃ D, Retains points 3 4 bad D := by
  have legal : bad ⊆ points.powersetCard 4 := fours (by decide)
  have meet : ∀ B ∈ bad, ∀ R ∈ bad, B ≠ R → (B ∩ R).card < 3 := by decide
  have ok : Input bad 3 := ⟨legal, packing_by_overlap points meet, by decide⟩
  have result := steiner_threshold points 3 4 bad (by decide) (by decide)
    admissible ok.1 ok.2.1 ok.2.2
  exact ⟨ok, trapped, fun h => trapped (result.1.mp h)⟩

end SimpleLeave.EightLabels

namespace SimpleLeave.ThresholdFloor
open Finset

def points : Finset ℕ := range 7
def old : Family ℕ := {{0,1,2,3}}

/-- Dropping the order divisor at rank zero makes even the empty
anchor fail to trigger. The floor says two short, but 6 does not divide 21. -/
theorem floor_trap :
    old ⊆ points.powersetCard 4 ∧
    (∀ T ∈ points.powersetCard 2, load old T ≤ 1) ∧
    old.card + 2 = points.card.choose 2 / (4 : ℕ).choose 2 ∧
    (∀ i : ℕ, 1 ≤ i → i < 2 →
      (4 - i).choose (2 - i) ∣ (points.card - i).choose (2 - i)) ∧
    PairRepairs points 2 4 old ∧ ¬ ∃ D, Retains points 2 4 old D := by
  have fit : ∀ B ∈ old, B ⊆ points ∧ B.card = 4 := by decide
  have meet : ∀ B ∈ old, ∀ R ∈ old, B ≠ R → (B ∩ R).card < 2 := by decide
  refine ⟨fun B h => mem_powersetCard.mpr (fit B h),
    packing_by_overlap points meet, by decide, ?_, ?_, ?_⟩
  · intro i lo hi
    have one : i = 1 := by omega
    subst i
    decide
  · intro I _ ci need
    have emp : I = ∅ := card_eq_zero.mp (by omega)
    subst I
    have wrong : (load old ∅ + 2) * (4 : ℕ).choose 2 ≠ points.card.choose 2 := by decide
    exact (wrong need).elim
  · rintro ⟨D, h⟩
    have size := Retains.volume h (by decide : 2 ≤ 4)
    rw [show (4 : ℕ).choose 2 = 6 by decide, show points.card.choose 2 = 21 by decide] at size
    omega

end SimpleLeave.ThresholdFloor
