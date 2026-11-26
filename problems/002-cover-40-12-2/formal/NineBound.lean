import CoreExtend9
import CoreExtendPhysical
import RelabelCover
import NinePrices
import NineAffine

namespace CoverForty.CoreExtend
open Finset Incidence

/-- Nonextension of every normalized row family excludes the same number of
doubled patterns in an arbitrary covering, with arbitrary block labels. -/
theorem bound_of_catalogue {n : ℕ} {catalogue : List (Masks n)}
    (checked : complete catalogue)
    (kill : ∀ R ∈ catalogue, ∀ B : Blocks, (∀ i, (B i).card ≤ 12) →
      L14.CoversPairs B → ∀ slots : Fin n × Bool ↪ Point,
        (∀ j c, row B (slots (j,c)) = decode R j) → False)
    {B : Blocks} (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B) :
    (ElevenCore.doubledTypes B).card < n := by
  classical
  by_contra! h
  obtain ⟨S,hS,hn⟩ := exists_subset_card_eq h
  obtain ⟨R,mem,τ,slots,align,_⟩ := doubled_set_normalizes checked cap cov hS hn
  exact kill R mem (relabel B τ) (fun i => cap (τ.symm i)) (relabel_cov cov τ) slots
    (fun j c => (relabel_row B τ _).trans (align j c))

theorem doubled_types_le_eight {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) : (ElevenCore.doubledTypes B).card ≤ 8 := by
  apply Nat.le_of_lt_succ
  apply bound_of_catalogue nine_complete _ cap cov
  intro R mem B hcap hcov slots align
  simp only [nineRepresentatives,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply PriceCertificate.exclude_nine1 hcap hcov slots
    exact fun j c => (align j c).trans ((by decide +kernel : ∀ k : Fin 9,
      decode ![15,113,897,1176,1314,2242,2324,4626,7169] k = (PriceCertificate.nine1Lines k).toFinset) j)
  · apply PriceCertificate.exclude_nine2 hcap hcov slots
    exact fun j c => (align j c).trans ((by decide +kernel : ∀ k : Fin 9,
      decode ![15,113,897,1188,1554,2242,2324,4386,7169] k = (PriceCertificate.nine2Lines k).toFinset) j)
  · apply NineAffine.exclude hcap hcov slots
    exact fun j c => (align j c).trans ((by decide +kernel : ∀ k : Fin 9,
      decode ![15,113,897,1170,1348,1576,2248,2338,2580] k = NineAffine.core k) j)

#print axioms doubled_types_le_eight
end CoverForty.CoreExtend
