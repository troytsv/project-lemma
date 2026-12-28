module

public import Lemma040.TetraDefs

@[expose] public section

namespace Capacity16.Tetra
open Finset Weighted
set_option autoImplicit false
set_option maxHeartbeats 1600000

def mid (D : Row) : Nat := if 0 ∈ D then 10 else if 1 ∈ D then 9 else 7
def spoke (D : Row) : Nat := if 0 ∈ D then 0 else if 1 ∈ D then 1 else 2
def second (D : Row) : Row :=
  if 0 ∈ D then cells 113 else if 1 ∈ D then cells 2338 else cells 4372
def stem (D : Row) : Row := insert (mid D) (D ∩ ribs)

theorem axis_cases {D : Row} (d : D ∈ diags) :
    D = cells 897 ∨ D = cells 1170 ∨ D = cells 1572 :=
  (show ∀ T ∈ diags, T = cells 897 ∨ T = cells 1170 ∨ T = cells 1572
    by decide +kernel) D d

theorem add_rows {S : Row} (sub : S ⊆ range 16) {f g : Nat → Nat}
    (col : ∀ i ∈ range 16, f i = g i) : (∑ i ∈ S, f i) = ∑ i ∈ S, g i :=
  sum_congr rfl fun i hi => col i (sub hi)

theorem sizes {S : Row} (sub : S ⊆ range 16) :
    S.card = cnt S ribs + cnt S mids + cnt S tips + cnt S tags := by
  have col : ∀ i ∈ range 16, (1 : Nat) = inside i ribs + inside i mids + inside i tips + inside i tags := by
    decide +kernel
  simpa only [← card_eq_sum_ones, sum_add_distrib, count_sum] using add_rows sub col

theorem priced {S : Row} (sub : S ⊆ range 16) :
    cost S = 2 * S.card + 3 * (2 * (cnt S ribs + cnt S mids) + cnt S tips) := by
  have col : ∀ i ∈ range 16, price i = 2 * 1 + 3 * (2 * (inside i ribs + inside i mids) + inside i tips) := by
    decide +kernel
  simpa only [cost, ← card_eq_sum_ones, sum_add_distrib, ← mul_sum, count_sum] using add_rows sub col

theorem at_verts {S : Row} (sub : S ⊆ range 16) :
    cnt S (cells 15) + cnt S (cells 113) + cnt S (cells 2338) + cnt S (cells 4372) =
      2 * cnt S ribs + cnt S tips := by
  have col : ∀ i ∈ range 16, inside i (cells 15) + inside i (cells 113) +
      inside i (cells 2338) + inside i (cells 4372) = 2 * inside i ribs + inside i tips := by
    decide +kernel
  simpa only [sum_add_distrib, ← mul_sum, count_sum] using add_rows sub col

theorem at_diags {S : Row} (sub : S ⊆ range 16) :
    cnt S (cells 897) + cnt S (cells 1170) + cnt S (cells 1572) =
      cnt S ribs + 2 * cnt S mids := by
  have col : ∀ i ∈ range 16, inside i (cells 897) + inside i (cells 1170) +
      inside i (cells 1572) = inside i ribs + 2 * inside i mids := by
    decide +kernel
  simpa only [sum_add_distrib, ← mul_sum, count_sum] using add_rows sub col

theorem axis_count {S : Row} (sub : S ⊆ range 16) {D : Row} (d : D ∈ diags) :
    cnt S D + inside (mid D) S = cnt S (D ∩ ribs) + cnt S mids := by
  have col : ∀ D ∈ diags, ∀ i ∈ range 16, inside i D + (if mid D = i then 1 else 0) =
      inside i (D ∩ ribs) + inside i mids := by
    decide +kernel
  simpa only [sum_add_distrib, count_sum, bit_sum] using add_rows sub (col D d)

theorem stem_count {S : Row} (sub : S ⊆ range 16) {D : Row} (d : D ∈ diags) :
    cnt S (stem D) = cnt S (D ∩ ribs) + inside (mid D) S := by
  have col : ∀ D ∈ diags, ∀ i ∈ range 16, inside i (stem D) = inside i (D ∩ ribs) + (if mid D = i then 1 else 0) := by
    decide +kernel
  simpa only [sum_add_distrib, count_sum, bit_sum] using add_rows sub (col D d)

theorem tag_join {S : Row} (sub : S ⊆ range 16) {D : Row} (d : D ∈ diags) :
    cnt S (stem D ∪ tags) = cnt S (stem D) + cnt S tags := by
  have col : ∀ D ∈ diags, ∀ i ∈ range 16, inside i (stem D ∪ tags) = inside i (stem D) + inside i tags := by
    decide +kernel
  simpa only [sum_add_distrib, count_sum] using add_rows sub (col D d)

theorem parallel {S : Row} (sub : S ⊆ range 16) {D : Row} (d : D ∈ diags) :
    cnt S (cells 15) + cnt S (second D) + cnt S (D ∩ ribs) =
      cnt S ribs + 2 * inside (spoke D) S + cnt S (tips ∩ (cells 15 ∪ second D)) := by
  have col : ∀ D ∈ diags, ∀ i ∈ range 16, inside i (cells 15) + inside i (second D) + inside i (D ∩ ribs) =
      inside i ribs + 2 * (if spoke D = i then 1 else 0) + inside i (tips ∩ (cells 15 ∪ second D)) := by
    decide +kernel
  simpa only [sum_add_distrib, ← mul_sum, count_sum, bit_sum] using add_rows sub (col D d)

end Capacity16.Tetra
