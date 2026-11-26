import PencilExclusion
import FourBound
import FourColored

namespace CoverForty.CoreExtend
open Finset Incidence PencilRows

def pencilLayout : Masks 5 := ![15,113,897,7169,1170]
def survivingFour : List (Masks 5) := markedFour.erase pencilLayout

theorem survivingFour_length : survivingFour.length = 5 := by decide +kernel

private theorem slots_of_doubled_rays {D : Blocks}
    (occurs : ∀ j, ray j ∈ ElevenCore.doubledTypes D) : ∃ slots, Rays D slots := by
  classical
  have w (j : Fin 4) := (ElevenCore.mem_doubledTypes.mp (occurs j)).2
  choose x y ne rx ry using w
  let g (t : Fin 4 × Bool) := if t.2 then y t.1 else x t.1
  have rowg (j : Fin 4) (b : Bool) : row D (g (j,b)) = ray j := by
    cases b
    · exact rx j
    · exact ry j
  have injRay : Function.Injective ray := by unfold Function.Injective; decide +kernel
  have inj : Function.Injective g := by
    rintro ⟨j,b⟩ ⟨k,c⟩ eq
    have equal := (rowg j b).symm.trans ((congrArg (row D) eq).trans (rowg k c))
    obtain rfl := injRay equal
    cases b <;> cases c
    · rfl
    · exact (ne _ eq).elim
    · exact (ne _ eq.symm).elim
    · rfl
  exact ⟨⟨g,inj⟩,rowg⟩

theorem exact_four_survivors {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    (count : (ElevenCore.doubledTypes B).card = 4) :
    ∃ R ∈ survivingFour, ∃ τ : Equiv.Perm Block, ∃ p : Fin 5 ↪ Point,
      (∀ i, row (relabel B τ) (p i) = decode R i) ∧
      ∀ i, row B (p i) ∈ ElevenCore.doubledTypes B ↔ i ≠ 4 := by
  classical
  obtain ⟨R,mem,τ,p,align,color⟩ := exact_four_marked full cov count
  have ne : R ≠ pencilLayout := by
    rintro rfl
    let D := relabel B τ
    have occurs (j : Fin 4) : ray j ∈ ElevenCore.doubledTypes D := by
      let k : Fin 5 := j.castSucc
      have original := (color k).mpr (Fin.castSucc_ne_last j)
      obtain ⟨_,x,y,xy,rx,ry⟩ := ElevenCore.mem_doubledTypes.mp original
      have map (z : Point) (eq : row B z = row B (p k)) : row D z = ray j := by
        change row (relabel B τ) z = _
        rw [relabel_row,eq,← relabel_row,align]
        exact (by decide +kernel : ∀ i : Fin 4, decode pencilLayout i.castSucc = ray i) j
      exact ElevenCore.mem_doubledTypes.mpr ⟨(by decide +kernel : ∀ i, (ray i).card = 4) j,
        x,y,xy,map x rx,map y ry⟩
    obtain ⟨slots,r⟩ := slots_of_doubled_rays occurs
    exact no_pencil (fun i => full (τ.symm i)) (relabel_cov cov τ) r ((relabel_doubled_card B τ).trans count)
  exact ⟨R,(List.mem_erase_of_ne ne).mpr mem,τ,p,align,color⟩

#print axioms exact_four_survivors

/-- In every capacity-twelve cover, at most three distinct doubled rank-four
types can contain the same block. Both copies of each type survive padding. -/
theorem pencil_degree_le_three {B : Blocks} (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B)
    (i : Block) : ((ElevenCore.doubledTypes B).filter (fun t => i ∈ t)).card ≤ 3 := by
  classical
  obtain ⟨D,full,covered,_,keep⟩ := pad_preserving_doubled cap cov
  have inside : (ElevenCore.doubledTypes B).filter (fun t => i ∈ t) ⊆
      (ElevenCore.doubledTypes D).filter (fun t => i ∈ t) := by
    intro t ht
    exact mem_filter.mpr ⟨keep (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  apply (card_le_card inside).trans
  by_contra! large
  let T := ElevenCore.doubledTypes D
  have sub : T.filter (fun t => i ∈ t) ⊆ T := filter_subset _ _
  have high : T.card ≤ 4 := full_doubled_types_le_four full covered
  have n := card_le_card sub
  change 3 < (T.filter (fun t => i ∈ t)).card at large
  have exactFour : T.card = 4 := by omega
  have eq := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨R,mem,τ,p,align,copies⟩ := exact_four_survivors full covered exactFour
  have witness : ∀ R ∈ survivingFour, ∀ b : Block, ∃ j : Fin 4, b ∉ decode R j.castSucc := by decide +kernel
  obtain ⟨j,missing⟩ := witness R mem (τ i)
  have actual : row D (p j.castSucc) ∈ T := (copies j.castSucc).mpr (Fin.castSucc_ne_last j)
  have hit := (mem_filter.mp (eq.symm ▸ actual : row D (p j.castSucc) ∈ T.filter (fun t => i ∈ t))).2
  apply missing
  rw [← align,relabel_row]
  exact mem_map.mpr ⟨i,hit,rfl⟩

#print axioms pencil_degree_le_three
end CoverForty.CoreExtend
