import CertifiedPhysical
import OneOverlapWords020

namespace OneOverlap020

def BranchesReject (p h a b : ℕ) : Prop :=
  ∀ pairs ≤ a / 2, ∀ cap ≤ pairs, ∀ x ∈ Words.branchWords p h a pairs cap,
    ∀ y < Radix.modulus p, (x : ZMod (Radix.modulus p)) * y = 1 →
      Radix.leafPass p a b x y = false

theorem no_physical_one_overlap_of_branches {p h a b : ℕ} [Fact p.Prime]
    (hp : 2 < p) (hwidth : p = 2*h+1) (hh : 0 < h)
    (hsize : Odd (a+b)) (hproduct : a*b = p*p+1) (hsmall : b < p*p)
    (hcert : BranchesReject p h a b)
    (S : Finset (DihedralGroup (p*p))) (cover : ∀ g, ∃ x ∈ S, ∃ y ∈ S, x*y⁻¹ = g)
    (split : ((BasisSpan014.rotations S).card = a ∧ (BasisSpan014.reflections S).card = b) ∨
      ((BasisSpan014.rotations S).card = b ∧ (BasisSpan014.reflections S).card = a)) : False := by
  let domain (x : ℕ) : Prop :=
    ∃ pairs cap, pairs ≤ a / 2 ∧ cap ≤ pairs ∧ x ∈ Words.branchWords p h a pairs cap
  have hcomplete : SearchedWords (p := p) a domain := by
    intro α hm hsym hmax
    exact Words.normalized_encode_mem_branch α h a hwidth hh hsym hm hmax
  have hreject : WordDomainRejects p a b domain := by
    intro x hx y hy hxy
    obtain ⟨pairs,cap,hpairs,hcap,hword⟩ := hx
    exact hcert pairs hpairs cap hcap x hword y hy hxy
  exact no_physical_one_overlap_of_word_domain_rejects hp hsize hproduct hsmall domain
    hcomplete hreject S cover split

theorem no_sharp_one_overlap_of_branches (p s h : ℕ) (prime : p.Prime) (_hs : 1 ≤ s)
    (hp : p = s * (s + 1) + 1) (hwidth : p = 2*h+1) (hh : 0 < h)
    (hcert : BranchesReject p h (p-s) (p+s+1))
    (S : Finset (DihedralGroup (p * p))) (cover : ∀ g, ∃ x ∈ S, ∃ y ∈ S, x*y⁻¹ = g)
    (split : ((BasisSpan014.rotations S).card = p - s ∧
        (BasisSpan014.reflections S).card = p + s + 1) ∨
      ((BasisSpan014.rotations S).card = p + s + 1 ∧
        (BasisSpan014.reflections S).card = p - s)) : False := by
  let _ : Fact p.Prime := ⟨prime⟩
  have hbig : 2 < p := by nlinarith
  have hsp : s < p := by nlinarith
  have hadd : p - s + s = p := Nat.sub_add_cancel hsp.le
  have hsize : Odd (p - s + (p + s + 1)) := ⟨p, by omega⟩
  have hrew : (p - s) * (p + s + 1) + s * (p + s + 1) = p * (p + s + 1) := by
    rw [← add_mul, hadd]
  have hprod : (p - s) * (p + s + 1) = p * p + 1 := by nlinarith
  have hsmall : p + s + 1 < p*p := calc
    p + s + 1 ≤ p*2 := by omega
    _ < p*p := Nat.mul_lt_mul_of_pos_left hbig (by omega)
  exact no_physical_one_overlap_of_branches hbig hwidth hh hsize hprod hsmall hcert S cover split

#print axioms no_sharp_one_overlap_of_branches

end OneOverlap020
