import OneOverlapWords020
import CertifiedPhysical
import Batch020
namespace OneOverlap020
open Certificate Words Radix
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private theorem reject_of_scan {p h a b : Nat} (ds : List Nat) (z : Nat)
    (hd : ∀ d ∈ ds, 1 < d ∧ d ∣ modulus p)
    (hc : scan (modulus p) ds (leafPass p a b) z (normalizedWords p h a) 1 = some 1) :
    WordDomainRejects p a b (fun x => x ∈ normalizedWords p h a) :=
  (scan_sound ds hd _ z _ 1 1 hc).2

theorem reject7 : WordDomainRejects 7 5 10 (fun x => x ∈ normalizedWords 7 3 5) :=
  reject_of_scan [] 35516 (by decide +kernel) (by decide +kernel)

theorem physical7 (S : Finset (DihedralGroup (7*7)))
    (cover : ∀ g, ∃ x ∈ S, ∃ y ∈ S, x*y⁻¹=g) :
    ¬ (((BasisSpan014.rotations S).card = 5 ∧ (BasisSpan014.reflections S).card = 10) ∨
       ((BasisSpan014.rotations S).card = 10 ∧ (BasisSpan014.reflections S).card = 5)) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact no_physical_one_overlap_of_word_domain_rejects (p := 7) (a := 5) (b := 10)
    (by decide) (by decide) (by decide) (by decide) _
    (fun α hm hs hmax => normalized_encode_mem_words α 3 5 (by decide) (by decide) hs hm hmax)
    reject7 S cover

#print axioms physical7
theorem reject13 : WordDomainRejects 13 10 17 (fun x => x ∈ normalizedWords 13 6 10) :=
  reject_of_scan [157] 217216586407434 (by decide +kernel) (by decide +kernel)

theorem physical13 (S : Finset (DihedralGroup (13*13)))
    (cover : ∀ g, ∃ x ∈ S, ∃ y ∈ S, x*y⁻¹=g) :
    ¬ (((BasisSpan014.rotations S).card = 10 ∧ (BasisSpan014.reflections S).card = 17) ∨
       ((BasisSpan014.rotations S).card = 17 ∧ (BasisSpan014.reflections S).card = 10)) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact no_physical_one_overlap_of_word_domain_rejects (p := 13) (a := 10) (b := 17)
    (by decide) (by decide) (by decide) (by decide) _
    (fun α hm hs hmax => normalized_encode_mem_words α 6 10 (by decide) (by decide) hs hm hmax)
    reject13 S cover

#print axioms physical13
end OneOverlap020
