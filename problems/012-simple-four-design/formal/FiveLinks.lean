import SetIncidence
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace Design13.Links
open Finset
abbrev Points := Finset (Fin 13)
abbrev Family := Finset Points

def through (D : Family) (P : Points) : Nat := (D.filter (P ⊆ ·)).card

private theorem derived (D : Family) (hd : IsFourBlockDesign D) (P : Points) (hp : P.card ≤ 4) :
    (13-P.card).choose (4-P.card) * 6 = through D P * (6-P.card).choose (4-P.card) := by
  classical
  let Qs := ((univ : Points).powersetCard 4).filter (P ⊆ ·)
  let Bs := D.filter (P ⊆ ·)
  have lhs (Q : Points) (hQ : Q ∈ Qs) :
      (Bs.filter (Q ⊆ ·)).card = 6 := by
    obtain ⟨h4, hPQ⟩ := mem_filter.mp hQ
    have e : Bs.filter (Q ⊆ ·) = D.filter (Q ⊆ ·) := by
      ext B
      simp only [Bs, mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hPQ.trans h.2⟩,h.2⟩⟩
    rw [e, hd.2 Q (mem_powersetCard.mp h4).2]
  have rhs (B : Points) (hB : B ∈ Bs) :
      (Qs.filter (· ⊆ B)).card = (6-P.card).choose (4-P.card) := by
    obtain ⟨hD, hPB⟩ := mem_filter.mp hB
    have e : Qs.filter (· ⊆ B) = (B.powersetCard 4).filter (P ⊆ ·) := by
      ext Q
      simp [Qs, and_comm, and_left_comm, and_assoc]
    rw [e, card_filter_powersetCard_subset P B 4 hPB hp, hd.1 _ hD]
  have count : (∑ Q ∈ Qs, (Bs.filter (Q ⊆ ·)).card) = ∑ B ∈ Bs, (Qs.filter (· ⊆ B)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [sum_congr rfl lhs, sum_congr rfl rhs] at count
  simpa [Qs, Bs, through, card_filter_powersetCard_subset P univ 4 (subset_univ _) hp] using count

private def base (t : Int) : Nat → Int
  | 0 => 286
  | 1 => 132
  | 2 => 55
  | 3 => 20
  | 4 => 6
  | _ => t

private theorem lower_through (D : Family) (hd : IsFourBlockDesign D) (C P : Points)
    (hc : C.card = 5) (hpc : P ⊆ C) :
    (through D P : Int) = base (through D C) P.card := by
  have hle := card_le_card hpc
  by_cases h : P.card = 5
  · have e := eq_of_subset_of_card_le hpc (by omega)
    subst P
    simp [hc, base]
  have h4 : P.card ≤ 4 := by omega
  have hnum := derived D hd P h4
  interval_cases k : P.card <;> simp [k, base, Nat.choose] at * <;> omega

def pattern (D : Family) (P F : Points) : Nat :=
  (D.filter (fun B => P ⊆ B ∧ Disjoint F B)).card

private def diff (t : Int) (i : Nat) : Nat → Int
  | 0 => base t i
  | j+1 => diff t i j - diff t (i+1) j

private theorem split (D : Family) (P F : Points) (x : Fin 13) :
    pattern D P F = pattern D (insert x P) F + pattern D P (insert x F) := by
  classical
  let a := D.filter (fun B => P ⊆ B ∧ Disjoint F B)
  have yes : a.filter (x ∈ ·) = D.filter (fun B => insert x P ⊆ B ∧ Disjoint F B) := by
    ext B
    simp [a, insert_subset_iff, and_assoc, and_left_comm, and_comm]
  have no : a.filter (x ∉ ·) = D.filter (fun B => P ⊆ B ∧ Disjoint (insert x F) B) := by
    ext B
    simp [a, and_assoc, and_left_comm, and_comm]
  have h := card_filter_add_card_filter_not (s:=a) (p:=fun B => x ∈ B)
  rw [yes,no] at h
  exact h.symm

private theorem pattern_eq (D : Family) (hd : IsFourBlockDesign D) (C : Points) (hc : C.card = 5)
    (P F : Points) (hs : P ∪ F ⊆ C) (hpf : Disjoint P F) :
    (pattern D P F : Int) = diff (through D C) P.card F.card := by
  induction F using Finset.induction_on generalizing P with
  | empty =>
    simpa [pattern, through, diff] using lower_through D hd C P hc (by simpa using hs)
  | @insert x F hx ih =>
    have hp : x ∉ P := by simpa using (Finset.disjoint_insert_right.mp hpf).1
    have dis := (Finset.disjoint_insert_right.mp hpf).2
    have a := ih P (by exact (Finset.union_subset_union_right (Finset.subset_insert x F)).trans hs) dis
    have b := ih (insert x P) (by simpa [insert_union, union_insert] using hs)
      (Finset.disjoint_insert_left.mpr ⟨hx,dis⟩)
    have sp := split D P F x
    rw [card_insert_of_notMem hx, diff, ← card_insert_of_notMem hp, ← a, ← b]
    omega

theorem disjoint_plus_containing (D : Family) (hd : IsFourBlockDesign D)
    (C : Points) (hc : C.card = 5) :
    (D.filter (fun B => Disjoint C B)).card + (D.filter (C ⊆ ·)).card = 6 := by
  have h := pattern_eq D hd C hc ∅ C (by simp) (by simp)
  simp [hc, diff, base, pattern, through] at h
  omega

#print axioms disjoint_plus_containing
end Design13.Links
