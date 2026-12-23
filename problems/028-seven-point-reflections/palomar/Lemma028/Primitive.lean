module

public import Lemma028.Forms
public import Mathlib.Algebra.GCDMonoid.Finset

@[expose] public section

namespace Balanced28
open Finset

def evenPart (A : Finset ℤ) (r m : ℤ) : Finset ℤ :=
  A.filter fun a => ((a-r)/m)%2 = 0

end Balanced28

namespace Join28
open Finset Balanced28

/-- Removing the full common factor gives both colours for any choice of origin.
All membership and cardinality assertions are still on the original labels. -/
theorem primitive (A : Finset ℤ) (r : ℤ) (hr : r ∈ A) (n : 1 < A.card) :
    let d := A.gcd (fun a => a-r)
    d ≠ 0 ∧ (∀ a ∈ A, d ∣ a-r) ∧
      0 < (evenPart A r d).card ∧ (evenPart A r d).card < A.card := by
  let d := A.gcd (fun a => a-r)
  obtain ⟨b,hb,ne⟩ := exists_mem_ne n r
  have hd : d ≠ 0 :=
    Finset.gcd_ne_zero_iff.mpr ⟨b,hb,sub_ne_zero.mpr ne⟩
  have common (a : ℤ) (ha : a ∈ A) : d ∣ a-r := Finset.gcd_dvd (f:=fun a => a-r) ha
  have origin : r ∈ evenPart A r d := by simp [evenPart,hr]
  refine ⟨hd,common,card_pos.mpr ⟨r,origin⟩,?_⟩
  change (evenPart A r d).card < A.card
  by_contra! h
  have eq : evenPart A r d = A := eq_of_subset_of_card_le (filter_subset _ A) h
  have more : d*2 ∣ d := by
    apply Finset.dvd_gcd (s:=A) (f:=fun a => a-r)
    intro a ha
    have hm : a ∈ evenPart A r d := eq.symm ▸ ha
    have even : ((a-r)/d)%2 = 0 := (mem_filter.mp hm).2
    refine ⟨((a-r)/d)/2,?_⟩
    rw [mul_assoc,show 2 * (((a-r)/d)/2) = (a-r)/d by omega]
    exact (Int.mul_ediv_cancel' (common a ha)).symm
  have impossible : (2:ℤ) ∣ 1 := (mul_dvd_mul_iff_left hd).mp (by simpa using more)
  exact (by decide : ¬ (2:ℤ) ∣ 1) impossible

end Join28
