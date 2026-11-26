import FourColoredTable
import MarkedFive

namespace CoverForty.CoreExtend
open Finset Incidence

/-- Under one relabeling of the physical blocks, all four doubled types and
one distinct singleton form one of six ordered five-line configurations. -/
theorem exact_four_marked {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    (count : (ElevenCore.doubledTypes B).card = 4) :
    ∃ R ∈ markedFour, ∃ τ : Equiv.Perm Block, ∃ p : Fin 5 ↪ Point,
      (∀ i, row (relabel B τ) (p i) = decode R i) ∧
      ∀ i, row B (p i) ∈ ElevenCore.doubledTypes B ↔ i ≠ 4 := by
  obtain ⟨f⟩ : Nonempty (MarkedLowFamily B 5 4) := by
    simpa [count] using universal_five_mark full cov
  obtain ⟨R,hR,σ,τ,align⟩ := unmarked_five_complete
    (fun i => row B (f.p i)) f.rank_four f.linear
  let D := relabel B τ
  have aligned (j : Fin 5) : row D (f.p (σ.symm j)) = decode R j := by
    rw [show row D (f.p (σ.symm j)) = (row B (f.p (σ.symm j))).map τ.toEmbedding from relabel_row ..]
    simpa only [Equiv.apply_symm_apply] using align (σ.symm j)
  have viable : R ∈ fourSources := by
    simp only [unmarkedFive,List.mem_cons,List.not_mem_nil,or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl
    · decide +kernel
    · let p (j : Fin 5) := f.p (σ.symm j)
      have rank4 (i : Fin 5) : rank D (p i) = 4 :=
        (congrArg Finset.card (aligned i)).trans
          ((by decide +kernel : ∀ j : Fin 5, (decode ![15,113,402,676,840] j).card = 4) i)
      have even : ∀ i : Block, 2 ∣ (univ.filter (fun j : Fin 5 => i ∈ decode ![15,113,402,676,840] j)).card :=
        by decide +kernel
      exact (no_even_five_rows (B := D) (fun i => (full (τ.symm i)).le) (relabel_cov cov τ)
        p rank4 (by simpa only [p,aligned] using even)).elim
    · decide +kernel
    · decide +kernel
  obtain ⟨S,mem,ρ,η,mark,rows⟩ := marked_four_complete viable (σ 4)
  let indices := σ.trans ρ
  have pi : Function.Injective f.p := fun _ _ e => f.rows_injective (congrArg (row B) e)
  let points : Fin 5 ↪ Point := indices.symm.toEmbedding.trans ⟨f.p,pi⟩
  refine ⟨S,mem,τ.trans η,points,?_,?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := indices.surjective j
    have pt : points (indices i) = f.p i := congrArg f.p (indices.symm_apply_apply i)
    rw [pt,relabel_row]
    change (row B (f.p i)).map (τ.toEmbedding.trans η.toEmbedding) = decode S (ρ (σ i))
    rw [← map_map,align,rows]
  · intro j
    obtain ⟨i,rfl⟩ := indices.surjective j
    have pt : points (indices i) = f.p i := congrArg f.p (indices.symm_apply_apply i)
    rw [pt,f.doubled]
    have ne : indices i ≠ 4 ↔ i ≠ 4 := by
      have mapped : indices i ≠ indices 4 ↔ i ≠ 4 := indices.injective.ne_iff
      rwa [show indices 4 = 4 from mark] at mapped
    exact ((by decide : ∀ k : Fin 5, k.val < 4 ↔ k ≠ 4) i).trans ne.symm

#print axioms exact_four_marked
end CoverForty.CoreExtend
