import ExactCountNormalize
import CoreExtend6
import FiveParity
import FivePackingExclusion

namespace CoverForty.CoreExtend
open Finset Incidence

def unmarkedFive : List (Masks 5) := [![15,113,897,1170,7169], ![15,113,402,676,840], ![170,212,263,537,1121], ![195,269,534,1066,2097]]

private theorem forget_mark (R : Masks 5) (mem : R ∈ FiveOrbit.representatives) :
    ∃ S ∈ unmarkedFive, ∃ f : Fin 5 → Fin 5, Function.Injective f ∧ ∀ j, R j = S (f j) := by
  simp only [FiveOrbit.representatives,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨![15,113,897,1170,7169],by decide +kernel,![0,1,2,3,4],?_,by decide +kernel⟩
    unfold Function.Injective
    decide +kernel
  · refine ⟨![15,113,897,1170,7169],by decide +kernel,![0,3,1,2,4],?_,by decide +kernel⟩
    unfold Function.Injective
    decide +kernel
  · refine ⟨![15,113,402,676,840],by decide +kernel,![0,1,2,3,4],?_,by decide +kernel⟩
    unfold Function.Injective
    decide +kernel
  · refine ⟨![170,212,263,537,1121],by decide +kernel,![0,1,2,3,4],?_,by decide +kernel⟩
    unfold Function.Injective
    decide +kernel
  · refine ⟨![170,212,263,537,1121],by decide +kernel,![0,2,1,3,4],?_,by decide +kernel⟩
    unfold Function.Injective
    decide +kernel
  · refine ⟨![170,212,263,537,1121],by decide +kernel,![2,3,0,1,4],?_,by decide +kernel⟩
    unfold Function.Injective
    decide +kernel
  · refine ⟨![195,269,534,1066,2097],by decide +kernel,![0,1,2,3,4],?_,by decide +kernel⟩
    unfold Function.Injective
    decide +kernel
  · refine ⟨![195,269,534,1066,2097],by decide +kernel,![1,2,0,3,4],?_,by decide +kernel⟩
    unfold Function.Injective
    decide +kernel
  · refine ⟨![195,269,534,1066,2097],by decide +kernel,![1,4,0,2,3],?_,by decide +kernel⟩
    unfold Function.Injective
    decide +kernel

theorem unmarked_five_complete : complete unmarkedFive := by
  intro L size lin
  obtain ⟨R,mem,σ,τ,align⟩ := five_complete L size lin
  obtain ⟨S,belongs,f,inj,eq⟩ := forget_mark R mem
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨S,belongs,σ.trans e,τ,fun j => (align j).trans ?_⟩
  exact congrArg decodeMask (eq (σ j))

def survivingFive : List (Masks 5) := [![170,212,263,537,1121], ![195,269,534,1066,2097]]

/-- Any full fifteen-block cover with exactly five doubled types realizes one
of two explicit five-row cores after transport of both physical copies. -/
theorem exact_five_survivors {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (count : (ElevenCore.doubledTypes B).card = 5) :
    ∃ R ∈ survivingFive, ∃ τ : Equiv.Perm Block, ∃ slots : Fin 5 × Bool ↪ Point,
      ∀ j c, row (relabel B τ) (slots (j,c)) = decode R j := by
  obtain ⟨R,mem,τ,slots,align⟩ := full_exact_count_normalizes unmarked_five_complete full cov count
  let D := relabel B τ
  have hfull : ∀ i, (D i).card = 12 := fun i => full (τ.symm i)
  have hcov := relabel_cov cov τ
  have exactFive := (relabel_doubled_card B τ).trans count
  simp only [unmarkedFive,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact (FivePacking.exclude_first hfull hcov slots align exactFive).elim
  · let p (j : Fin 5) := slots (j,false)
    have rank4 : ∀ i, rank D (p i) = 4 := by
      intro i
      exact ((congrArg Finset.card (align i false)).trans
        ((by decide +kernel : ∀ j : Fin 5, (decode ![15,113,402,676,840] j).card = 4) i))
    have even : ∀ i : Block, 2 ∣ (univ.filter (fun j : Fin 5 => i ∈ decode ![15,113,402,676,840] j)).card := by decide +kernel
    exact (no_even_five_rows (fun i => (hfull i).le) hcov p rank4
      (by simpa only [p,D,align] using even)).elim
  · exact ⟨_,by decide +kernel,τ,slots,align⟩
  · exact ⟨_,by decide +kernel,τ,slots,align⟩

#print axioms exact_five_survivors
end CoverForty.CoreExtend
