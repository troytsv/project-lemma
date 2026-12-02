import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset

namespace Design16.Bisection
open Finset
abbrev Points := Finset (Fin 16)
abbrev Family := Finset Points
def through (D : Family) (P : Points) := (D.filter (P ⊆ ·)).card
def Design (D : Family) : Prop := (∀ B ∈ D, B.card = 7) ∧ ∀ T : Points, T.card = 3 → through D T = 5
private theorem derived (D : Family) (hd : Design D) (P : Points) (hp : P.card ≤ 3) :
    (16-P.card).choose (3-P.card) * 5 = through D P * (7-P.card).choose (3-P.card) := by
  classical
  let Qs := ((univ : Points).powersetCard 3).filter (P ⊆ ·)
  let Bs := D.filter (P ⊆ ·)
  have lhs (Q : Points) (hQ : Q ∈ Qs) :
      (Bs.filter (Q ⊆ ·)).card = 5 := by
    obtain ⟨h4, hPQ⟩ := mem_filter.mp hQ
    have e : Bs.filter (Q ⊆ ·) = D.filter (Q ⊆ ·) := by
      ext B
      simp only [Bs, mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hPQ.trans h.2⟩,h.2⟩⟩
    rw [e]; exact hd.2 Q (mem_powersetCard.mp h4).2
  have rhs (B : Points) (hB : B ∈ Bs) :
      (Qs.filter (· ⊆ B)).card = (7-P.card).choose (3-P.card) := by
    obtain ⟨hD, hPB⟩ := mem_filter.mp hB
    have e : Qs.filter (· ⊆ B) = (B.powersetCard 3).filter (P ⊆ ·) := by
      ext Q
      simp [Qs, and_comm, and_left_comm, and_assoc]
    rw [e, card_filter_powersetCard_subset P B 3 hPB hp, hd.1 _ hD]
  have count : (∑ Q ∈ Qs, (Bs.filter (Q ⊆ ·)).card) = ∑ B ∈ Bs, (Qs.filter (· ⊆ B)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [sum_congr rfl lhs, sum_congr rfl rhs] at count
  simpa [Qs, Bs, through, card_filter_powersetCard_subset P univ 3 (subset_univ _) hp] using count


def multiplicity : Nat → Nat
  | 0 => 80
  | 1 => 35
  | 2 => 14
  | _ => 5

theorem lower (D : Family) (hd : Design D) (P : Points) (h : P.card ≤ 3) :
    through D P = multiplicity P.card := by
  have num := derived D hd P h
  interval_cases m : P.card <;> simp [m,multiplicity,Nat.choose] at * <;> omega

end Design16.Bisection
