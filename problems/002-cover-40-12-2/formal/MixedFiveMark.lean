import FiveReduction

/-! The marked-pair catalogue covers exact two and exact three doubled types. -/
namespace CoverForty.FiveOrbit

open Finset Incidence

/-- In this normalization the marked pair has the minority multiplicity. -/
def mixedDoubled (d : ℕ) (i : Line) : Prop :=
  if d = 2 then i.val < 2 else 2 ≤ i.val

instance (d : ℕ) (i : Line) : Decidable (mixedDoubled d i) := by
  unfold mixedDoubled
  infer_instance

structure MixedFiveMark (B : Blocks) (d : ℕ) (R : Line → ℕ) (τ : Equiv.Perm Block) where
  p : Line ↪ Point
  align : ∀ i, (row B (p i)).map τ.toEmbedding = decode R i
  rank_four : ∀ i, rank B (p i) = 4
  hits_one : ∀ i j, i ≠ j → hits B (p i) (p j) = 1
  doubled : ∀ i, row B (p i) ∈ ElevenCore.doubledTypes B ↔ mixedDoubled d i
  all_doubled : ∀ T ∈ ElevenCore.doubledTypes B, ∃ i, mixedDoubled d i ∧ row B (p i) = T
  twin : ∀ i, mixedDoubled d i → ∃ q, q ≠ p i ∧ row B q = row B (p i)
  singleton : ∀ i, ¬mixedDoubled d i → ∀ q, row B q = row B (p i) → q = p i

private def rotate : Line → Line := ![3,4,0,1,2]

private noncomputable def shift (d : ℕ) : Equiv.Perm Line :=
  if d = 2 then Equiv.refl _ else
    Equiv.ofBijective rotate (Finite.injective_iff_bijective.mp (by
      unfold Function.Injective
      decide +kernel))

private theorem shift_color {d : ℕ} (hd : d = 2 ∨ d = 3) (i : Line) :
    (shift d i).val < d ↔ mixedDoubled d i := by
  rcases hd with rfl | rfl
  · simp [shift,mixedDoubled]
  · have h : ∀ i : Line, (rotate i).val < 3 ↔ 2 ≤ i.val := by decide +kernel
    simpa [shift,mixedDoubled] using h i

private theorem mark_color {d : ℕ} {σ : Equiv.Perm Line} (hs : σ ∈ markedPermutations)
    (i : Line) : mixedDoubled d (σ.symm i) ↔ mixedDoubled d i := by
  have e := markedPermutations_marked σ hs (σ.symm i)
  rw [Equiv.apply_symm_apply] at e
  by_cases h : d = 2
  · simpa [mixedDoubled,h] using e.symm
  · simp only [mixedDoubled,ite_eq_right h]
    omega

/-- The physical points are kept in the original cover. The single permutation
only transports the block coordinates. -/
theorem exact_two_or_three_marked {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {d : ℕ} (hd : d = 2 ∨ d = 3)
    (count : (ElevenCore.doubledTypes B).card = d) :
    ∃ R ∈ eightReps, ∃ τ : Equiv.Perm Block, Nonempty (MixedFiveMark B d R τ) := by
  classical
  have small : d ≤ 5 := by rcases hd with rfl | rfl <;> decide
  obtain ⟨f⟩ := (show Nonempty (MarkedLowFamily B 5 d) from by
    simpa only [count,min_eq_left small] using universal_five_mark full cov)
  let ρ := shift d
  let L : Lines := fun i => row B (f.p (ρ i))
  obtain ⟨σ,hs,R,inR,τ,rows⟩ := five_lines_normalize L
    (fun i => f.rank_four (ρ i)) (fun i j ne => f.linear _ _ (ρ.injective.ne ne))
  let original (i : Line) : Line := ρ (σ.symm i)
  let g (i : Line) : Point := f.p (original i)
  have rowInj : Function.Injective (fun i => row B (g i)) := by
    intro i j same
    exact σ.symm.injective (ρ.injective (f.rows_injective same))
  have align (i : Line) : (row B (g i)).map τ.toEmbedding = decode R i := by
    simpa [g,original,L] using rows (σ.symm i)
  have rankG (i : Line) : rank B (g i) = 4 := f.rank_four (original i)
  have color (i : Line) : (original i).val < d ↔ mixedDoubled d i :=
    (shift_color hd (σ.symm i)).trans (mark_color hs i)
  have doubled (i : Line) : row B (g i) ∈ ElevenCore.doubledTypes B ↔ mixedDoubled d i :=
    (f.doubled (original i)).trans (color i)
  have notEven : R ≠ evenRep := by
    intro eq
    subst R
    have par : ∀ i : Block, 2 ∣
        (univ.filter (fun j : Line => i ∈ decode evenRep j)).card := by decide +kernel
    have r (i : Line) : row (relabel B τ) (g i) = decode evenRep i := by
      rw [relabel_row,align]
    apply no_even_five_rows (B := relabel B τ) (fun i => (full (τ.symm i)).le)
      (relabel_cov cov τ) g
    · intro i
      simpa [rank,relabel_row] using rankG i
    · simpa only [r] using par
  let I := (univ : Finset Line).filter (mixedDoubled d)
  let D := I.image fun i => row B (g i)
  have inside : D ⊆ ElevenCore.doubledTypes B := by
    intro T hT
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hT
    exact (doubled i).mpr (mem_filter.mp hi).2
  have ci : I.card = d := by
    rcases hd with rfl | rfl
    · exact (by decide +kernel : ((univ : Finset Line).filter (mixedDoubled 2)).card = 2)
    · exact (by decide +kernel : ((univ : Finset Line).filter (mixedDoubled 3)).card = 3)
  have cd : D.card = d := by rw [show D = I.image (fun i => row B (g i)) from rfl,
    card_image_of_injective _ rowInj,ci]
  have labelEq := eq_of_subset_of_card_le inside (by rw [cd,count])
  refine ⟨R,(List.mem_erase_of_ne notEven).mpr inR,τ,⟨{
    p := ⟨g,fun _ _ eq => rowInj (congrArg (row B) eq)⟩
    align := align
    rank_four := rankG
    hits_one := fun i j ne => f.linear _ _ (ρ.injective.ne (σ.symm.injective.ne ne))
    doubled := doubled
    all_doubled := ?_
    twin := fun i hi => f.twin (original i) ((color i).mpr hi)
    singleton := fun i hi q eq => f.singleton (original i)
      (Nat.le_of_not_gt (fun lt => hi ((color i).mp lt))) q eq
  }⟩⟩
  intro T hT
  obtain ⟨i,hi,e⟩ := mem_image.mp (labelEq.symm ▸ hT : T ∈ D)
  exact ⟨i,(mem_filter.mp hi).2,e⟩

theorem exact_two_marked {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (count : (ElevenCore.doubledTypes B).card = 2) :
    ∃ R ∈ eightReps, ∃ τ : Equiv.Perm Block, Nonempty (MixedFiveMark B 2 R τ) :=
  exact_two_or_three_marked full cov (Or.inl rfl) count

theorem exact_three_marked {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (count : (ElevenCore.doubledTypes B).card = 3) :
    ∃ R ∈ eightReps, ∃ τ : Equiv.Perm Block, Nonempty (MixedFiveMark B 3 R τ) :=
  exact_two_or_three_marked full cov (Or.inr rfl) count

#print axioms exact_two_marked
#print axioms exact_three_marked

end CoverForty.FiveOrbit
