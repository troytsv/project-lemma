module

public import Lemma040.PLLighter
public import Lemma040.PLList
public import Lemma040.MDFinal

@[expose] public section

namespace Prefix16
open Heavy16 Finset Cov
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {A : List Nat} {F : Family} {v : Weight} {e : Equiv.Perm Nat}

/-- Independent of the number of slots and the mechanism that found the bill.
    Validity is needed only for the row sums, through distinct decoded sets. -/
theorem excludes {p h : Nat} (row : send e F = fam A) (nd : (A.map cells).Nodup)
    (x : ℝ) (slots : F.card ≤ p) (nonneg : 0 ≤ x) (floor : ∀ S ∈ F, x ≤ v S)
    (meet : ∀ S ∈ F, ∀ T ∈ F, (S ∩ T).Nonempty)
    (matrix : ∀ S ∈ F, (∑ T ∈ F, contact S T * v T) ≤ 21)
    (mass : (h : ℝ) ≤ 40 * ((∑ T ∈ F, v T) + ((p - F.card : Nat) : ℝ)*x))
    (d : Nat) (u : List Nat) : ¬ MinDual.Cert p h A d u := by
  intro bill
  apply MinDual.sound ((MinDual.test_iff p h A d u).mpr bill)
    (fun b => v (original e b)) x ((row_length row nd).le.trans slots) nonneg
  · exact fun _ ha => floor _ (read_mem row ha)
  · intro a ha
    rw [read_row row nd meet v ha]
    exact matrix _ (read_mem row ha)
  · rw [read_sum row nd v,row_length row nd]
    exact mass

/-- At the six-row threshold equality is enough to refute a strict cut. -/
theorem Stage.no_bill (s : Stage F v) {S : Mask} (hs : S ∈ F)
    (small : ∀ T ∈ F, v S ≤ v T) (row : send e F = fam A)
    (nd : (A.map cells).Nodup) (d : Nat) (u : List Nat) :
    ¬ MinDual.Cert 10 1560 A d u := by
  refine excludes row nd (v S) s.short (s.nonneg S hs) small s.meet s.matrix ?_ d u
  have scale : ((1560 : Nat) : ℝ) ≤ 40 * 39 := by
    exact_mod_cast (show (1560 : Nat) ≤ 40 * 39 by decide)
  have pos : (0 : ℝ) ≤ 40 := by exact_mod_cast (show (0 : Nat) ≤ 40 by decide)
  exact scale.trans (mul_le_mul_of_nonneg_left (s.large S hs) pos)

end Prefix16
