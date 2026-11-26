import PencilTransverseMarked
import PublicationSpec

namespace CoverForty.CoreExtend
open Finset Incidence PencilRows

theorem sixteen_layout_contract : PublicationSpec.sixteenMarkedLayouts := by
  intro B full cov
  rcases sixteen_marked_layouts full cov with ⟨h,R,mem,τ,⟨mark⟩⟩ |
    ⟨h,R,mem,τ,⟨mark⟩⟩ | ⟨h,R,mem,τ,p,align,copies⟩
  all_goals
    change (PublicationSpec.repeatedLowTypes B).card = _ at h
    simp only [h]
  · refine ⟨by decide,R,?_,τ,mark.p,mark.align,mark.doubled⟩
    exact (show remainingMixed false = PublicationSpec.fiveRowLayouts.drop 2 by decide +kernel) ▸ mem
  · refine ⟨by decide,R,?_,τ,mark.p,mark.align,mark.doubled⟩
    exact (show remainingMixed true = PublicationSpec.fiveRowLayouts.drop 2 by decide +kernel) ▸ mem
  · refine ⟨by decide,R,?_,τ,p,fun j => (relabel_row B τ _).symm.trans (align j),copies⟩
    exact (show remainingFour = PublicationSpec.fourMarkedLayouts.drop 2 by decide +kernel) ▸ mem

theorem two_core_contract : PublicationSpec.twoCoreFeasibility := by
  constructor
  · intro h
    obtain ⟨B,full,cov⟩ := (feasible_iff_exact (by decide : 12 ≤ 40)).mp h
    obtain ⟨_,R,member,τ,p,align,_⟩ := sixteen_layout_contract full cov
    let L := PublicationSpec.fiveRowLayouts.drop 2 ++ PublicationSpec.fourMarkedLayouts.drop 2
    have mem : R ∈ L := by
      split_ifs at member
      · exact List.mem_append_right _ member
      · exact List.mem_append_left _ member
    have reorder : ∀ r ∈ L, ∃ t ∈ PublicationSpec.lastTwoFiveRows,
        ∀ j : Fin 5, ∃ k : Fin 5, r k = t j := by decide +kernel
    obtain ⟨T,ht,matching⟩ := reorder R mem
    choose k hk using matching
    have inj := (show ∀ t ∈ PublicationSpec.lastTwoFiveRows, Function.Injective t by decide +kernel) T ht
    have ki : Function.Injective k := fun i j eq => inj ((hk i).symm.trans ((congrArg R eq).trans (hk j)))
    refine ⟨T,ht,relabel B τ,(fun i => full (τ.symm i)),relabel_cov cov τ,
      ⟨fun i => p (k i), p.injective.comp ki⟩,?_⟩
    intro j
    exact (relabel_row B τ _).trans ((align (k j)).trans (by rw [hk]))
  · rintro ⟨_,_,B,full,cov,_⟩
    exact ⟨B,fun i => (full i).le,cov⟩

theorem transverse_contract : PublicationSpec.excludesSingleTransverse := by
  intro B full cov reps twin all
  choose a ha using reps
  have zero : wordRow zeroWord = BranchPrice.maskRow 1170 := by decide +kernel
  refine no_transverse_pencil full cov a (fun j => (ha j).trans (concrete_rays j).symm) ⟨zero.symm ▸ twin,?_⟩
  intro T ht
  rcases all T ht with eq | ⟨j,hj⟩
  · exact Or.inl (eq.trans zero.symm)
  · exact Or.inr ⟨j,hj.trans (concrete_rays j).symm⟩

#print axioms sixteen_layout_contract
#print axioms two_core_contract
#print axioms transverse_contract
end CoverForty.CoreExtend
