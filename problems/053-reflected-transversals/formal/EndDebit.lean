import EDSide

namespace CriticalJoin.Greedy.EndDebit
open Finset RealPrice Restrict Restrict.Common
set_option autoImplicit false

universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
  {I : Finset ι} {F : ι → Finset α} {W U S D : Finset α} {x : ι → ℝ}

/-- A one-point side must lack triples. No other side needs this restriction. -/
theorem end_debit (h : Traces I F W x U) (e : EndSide I F U S)
    (single : S.card = 1 → ∀ i ∈ active I F S, (F i ∩ U).card ≠ 3) :
    16 ≤ ∑ i ∈ active I F S,
      (3 - ((F i ∩ U).card : ℝ)) * C (orig F W i) (x i) := by
  by_cases h1 : S.card = 1
  · exact at_one h e h1 (single h1)
  · have h2 := e.1
    obtain ⟨T,_,side,_⟩ := e.2
    have hp := card_pos.mpr side.2.1
    exact at_many h e (by omega)

/-- Only the active indices must be disjoint. Each EndSide supplies its own
cut and omission. Neither the current triple nor its retained labels need agree. -/
theorem two_debit (h : Traces I F W x U)
    (single : ∀ A : Finset α, EndSide I F U A → A.card = 1 →
      ∀ i ∈ active I F A, (F i ∩ U).card ≠ 3)
    (sep : Separated I F S D) (e : EndSide I F U S) (f : EndSide I F U D) :
    32 ≤ ∑ i ∈ active I F U,
      (3 - ((F i ∩ U).card : ℝ)) * C (orig F W i) (x i) := by
  have su : S ∪ D ⊆ U := union_subset (inside e) (inside f)
  change 32 ≤ ∑ i ∈ active I F U, debit F W U x i
  calc
    (32 : ℝ) = 16 + 16 := by norm_num
    _ ≤ (∑ i ∈ active I F S, debit F W U x i) +
        ∑ i ∈ active I F D, debit F W U x i :=
      add_le_add (end_debit h e (single _ e)) (end_debit h f (single _ f))
    _ = ∑ i ∈ active I F (S ∪ D), debit F W U x i := by
      rw [active_disjUnion sep]
      exact (sum_disjUnion (f := debit F W U x)
        (show Disjoint (active I F S) (active I F D) from sep)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (active_mono su) (fun _ hi _ => nonneg h hi)

/-- Use precisely the existential conclusion of Common.Target. -/
theorem of_sides (h : Traces I F W x U)
    (single : ∀ A : Finset α, EndSide I F U A → A.card = 1 →
      ∀ i ∈ active I F A, (F i ∩ U).card ≠ 3)
    (sides : ∃ A B, Separated I F A B ∧ EndSide I F U A ∧ EndSide I F U B) :
    32 ≤ ∑ i ∈ active I F U,
      (3 - ((F i ∩ U).card : ℝ)) * C (orig F W i) (x i) := by
  obtain ⟨A,B,sep,e,f⟩ := sides
  exact two_debit h single sep e f

end CriticalJoin.Greedy.EndDebit
