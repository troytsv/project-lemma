module

public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace Design16.FourthOrder
open Finset

abbrev Points := Finset (Fin 16)

def multiplicity : Nat → Nat
  | 0 => 80
  | 1 => 35
  | 2 => 14
  | _ => 5

theorem lower {ι : Type*} (I : Finset ι) (B : ι → Points)
    (sz : ∀ i ∈ I, (B i).card = 7)
    (bal : ∀ T : Points, T.card = 3 → (I.filter (fun i => T ⊆ B i)).card = 5)
    (P : Points) (hp : P.card ≤ 3) :
    (I.filter (fun i => P ⊆ B i)).card = multiplicity P.card := by
  classical
  let Qs := ((univ : Points).powersetCard 3).filter (P ⊆ ·)
  let Bs := I.filter (fun i => P ⊆ B i)
  have lhs (Q : Points) (hQ : Q ∈ Qs) :
      (Bs.filter (fun i => Q ⊆ B i)).card = 5 := by
    obtain ⟨h4, hPQ⟩ := mem_filter.mp hQ
    have e : Bs.filter (fun i => Q ⊆ B i) = I.filter (fun i => Q ⊆ B i) := by
      ext i
      simp only [Bs, mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hPQ.trans h.2⟩,h.2⟩⟩
    rw [e]
    exact bal Q (mem_powersetCard.mp h4).2
  have rhs (i : ι) (hi : i ∈ Bs) :
      (Qs.filter (· ⊆ B i)).card = (7-P.card).choose (3-P.card) := by
    obtain ⟨hI, hPB⟩ := mem_filter.mp hi
    have e : Qs.filter (· ⊆ B i) = ((B i).powersetCard 3).filter (P ⊆ ·) := by
      ext Q
      simp [Qs, and_comm, and_left_comm, and_assoc]
    rw [e, card_filter_powersetCard_subset P (B i) 3 hPB hp, sz _ hI]
  have count : (∑ Q ∈ Qs, (Bs.filter (fun i => Q ⊆ B i)).card) =
      ∑ i ∈ Bs, (Qs.filter (· ⊆ B i)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [sum_congr rfl lhs, sum_congr rfl rhs] at count
  have num : (16-P.card).choose (3-P.card) * 5 =
      (I.filter (fun i => P ⊆ B i)).card * (7-P.card).choose (3-P.card) := by
    simpa [Qs, Bs, card_filter_powersetCard_subset P univ 3 (subset_univ _) hp] using count
  interval_cases m : P.card <;> simp [m, multiplicity, Nat.choose] at * <;> omega

private def hist {ι : Type*} (I : Finset ι) (B : ι → Points) (A : Points) (j : Nat) :=
  (I.filter (fun i => (B i ∩ A).card = j)).card

private theorem moment {ι : Type*} (I : Finset ι) (B : ι → Points)
    (sz : ∀ i ∈ I, (B i).card = 7)
    (bal : ∀ T : Points, T.card = 3 → (I.filter (fun i => T ⊆ B i)).card = 5)
    (A : Points) {t : Nat} (ht : t ≤ 3) :
    ∑ j ∈ range 8, hist I B A j * j.choose t = A.card.choose t * multiplicity t := by
  classical
  have mem (i : ι) (hi : i ∈ I) : (B i ∩ A).card ∈ range 8 := by
    have e := card_le_card (inter_subset_left (s₁ := B i) (s₂ := A))
    have h7 := sz i hi
    exact mem_range.mpr (by omega)
  have fib := sum_fiberwise_of_maps_to' (s := I) (t := range 8)
    (g := fun i => (B i ∩ A).card) mem (fun j => j.choose t)
  calc
    _ = ∑ i ∈ I, (B i ∩ A).card.choose t := by simpa [hist] using fib
    _ = ∑ i ∈ I, ∑ Q ∈ A.powersetCard t, (if Q ⊆ B i then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro i _
      have within : (B i ∩ A).powersetCard t =
          (A.powersetCard t).filter (fun Q => Q ⊆ B i) := by
        ext Q
        simp only [mem_powersetCard, mem_filter, subset_inter_iff]
        tauto
      rw [← card_powersetCard, within]
      simp
    _ = ∑ Q ∈ A.powersetCard t, ∑ i ∈ I, (if Q ⊆ B i then 1 else 0 : ℕ) := sum_comm
    _ = ∑ _Q ∈ A.powersetCard t, multiplicity t := by
      apply sum_congr rfl
      intro Q hQ
      have e := (mem_powersetCard.mp hQ).2
      simpa [e] using lower I B sz bal Q (by omega)
    _ = _ := by simp

def incidence (D : Finset Points) (Q : Points) : ℕ :=
  (D.filter (Q ⊆ ·)).card

private theorem fourth_local (D : Finset Points)
    (sz : ∀ B ∈ D, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (D.filter (T ⊆ ·)).card = 5)
    (A : Points) (hA : A ∈ D) : 61 ≤ ∑ B ∈ D, (B ∩ A).card.choose 4 := by
  have derived (j : ℕ) (hj : j ≤ 3) :=
    moment D id sz bal A hj
  have e0 := derived 0 (by decide)
  have e1 := derived 1 (by decide)
  have e2 := derived 2 (by decide)
  have e3 := derived 3 (by decide)
  have one : 1 ≤ hist D id A 7 :=
    card_pos.mpr ⟨A,mem_filter.mpr ⟨hA,by simpa using sz A hA⟩⟩
  have bounds (B : Points) (hB : B ∈ D) : (B ∩ A).card ∈ range 8 := by
    have le := card_le_card (inter_subset_left (s₁ := B) (s₂ := A))
    have seven := sz B hB
    exact mem_range.mpr (by omega)
  have fib := sum_fiberwise_of_maps_to' (s := D) (t := range 8)
    (g := fun B => (B ∩ A).card) bounds (fun j => j.choose 4)
  rw [show (∑ B ∈ D, (B ∩ A).card.choose 4) =
    ∑ j ∈ range 8, hist D id A j * j.choose 4 by simpa [hist] using fib.symm]
  simp [sum_range_succ, sz A hA, multiplicity, Nat.choose] at e0 e1 e2 e3 ⊢
  omega

private theorem fourth_local_sum (D : Finset Points) (A : Points) :
    (∑ B ∈ D, (B ∩ A).card.choose 4) = ∑ Q ∈ A.powersetCard 4, incidence D Q := by
  calc
    _ = ∑ B ∈ D, ∑ Q ∈ A.powersetCard 4, (if Q ⊆ B then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro B _
      have eq : (B ∩ A).powersetCard 4 = (A.powersetCard 4).filter (· ⊆ B) := by
        ext Q
        simp only [mem_powersetCard,mem_filter,subset_inter_iff]
        tauto
      rw [← card_powersetCard,eq]
      simp
    _ = ∑ Q ∈ A.powersetCard 4, ∑ B ∈ D, (if Q ⊆ B then 1 else 0 : ℕ) := sum_comm
    _ = _ := by simp [incidence]

private def quartets := (univ : Points).powersetCard 4

private theorem fourth_exchange (D : Finset Points) (w : Points → ℕ) :
    (∑ B ∈ D, ∑ Q ∈ B.powersetCard 4, w Q) = ∑ Q ∈ quartets, incidence D Q * w Q := by
  calc
    _ = ∑ B ∈ D, ∑ Q ∈ quartets, if Q ⊆ B then w Q else 0 := by
      apply sum_congr rfl
      intro B _
      have eq : B.powersetCard 4 = quartets.filter (· ⊆ B) := by
        ext Q
        simp [quartets,and_comm]
      rw [eq,sum_filter]
    _ = ∑ Q ∈ quartets, ∑ B ∈ D, if Q ⊆ B then w Q else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro Q _
      rw [← sum_filter]
      simp [incidence]

private theorem fourth_bounds (D : Finset Points)
    (sz : ∀ B ∈ D, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (D.filter (T ⊆ ·)).card = 5) :
    (∑ Q ∈ quartets, incidence D Q) = 2800 ∧
    4880 ≤ ∑ Q ∈ quartets, incidence D Q ^ 2 := by
  have n := lower D id sz bal ∅ (by simp)
  have eighty : D.card = 80 := by simpa [multiplicity] using n
  constructor
  · have e := fourth_exchange D (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one,card_powersetCard] at e
    have h : (∑ B ∈ D, B.card.choose 4) = 2800 := by
      calc
        _ = ∑ _B ∈ D, (35 : ℕ) := sum_congr rfl (fun B hB => by rw [sz B hB]; decide)
        _ = _ := by simp [eighty]
    exact e.symm.trans h
  · have h := sum_le_sum (s := D) (f := fun _ => (61 : ℕ)) (fun B hB => fourth_local D sz bal B hB)
    simp only [sum_const,nsmul_eq_mul,eighty] at h
    simp_rw [fourth_local_sum] at h
    rw [fourth_exchange] at h
    simpa [pow_two] using h

private theorem even_fourth (x : ℤ) : 2 * (((x - 1) * (x - 2)) / 2) = (x - 1) * (x - 2) := by
  by_cases h : x % 2 = 0
  · rw [show x - 2 = 2 * (x / 2 - 1) by omega, ← mul_assoc, mul_comm (x-1) 2, mul_assoc]
    omega
  · rw [show x - 1 = 2 * (x / 2) by omega, mul_assoc]
    omega

/-- Sum of the nonnegative quartic-incidence penalties in the physical design. -/
theorem fourth_penalty_bound (D : Finset Points)
    (sz : ∀ B ∈ D, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (D.filter (T ⊆ ·)).card = 5) :
    (60 : ℤ) ≤ ∑ Q ∈ (univ : Points).powersetCard 4,
      (((incidence D Q : ℤ) - 1) * ((incidence D Q : ℤ) - 2)) / 2 := by
  obtain ⟨n1,n2⟩ := fourth_bounds D sz bal
  have s1 : (∑ Q ∈ quartets, (incidence D Q : ℤ)) = 2800 := by exact_mod_cast n1
  have s2 : (4880 : ℤ) ≤ ∑ Q ∈ quartets, (incidence D Q : ℤ)^2 := by exact_mod_cast n2
  have c : quartets.card = 1820 := by
    simp only [quartets,card_powersetCard,card_univ,Fintype.card_fin]
    decide
  have e : (2 : ℤ) * (∑ Q ∈ quartets,
      (((incidence D Q : ℤ)-1)*((incidence D Q : ℤ)-2))/2) =
      (∑ Q ∈ quartets, (incidence D Q : ℤ)^2) -
        3 * (∑ Q ∈ quartets, (incidence D Q : ℤ)) + 3640 := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    have two : (∑ _Q ∈ quartets, (2 : ℤ)) = 3640 := by simp [c]
    rw [← two,← sum_add_distrib]
    apply sum_congr rfl
    intro Q _
    rw [even_fourth]
    ring
  change (60 : ℤ) ≤ ∑ Q ∈ quartets,
      (((incidence D Q : ℤ)-1)*((incidence D Q : ℤ)-2))/2
  omega

/-- Some quartet is uncovered or occurs in at least three physical blocks. -/
theorem fourth_unbalanced (D : Finset Points)
    (sz : ∀ B ∈ D, B.card = 7)
    (bal : ∀ T : Points, T.card = 3 → (D.filter (T ⊆ ·)).card = 5) :
    ∃ Q : Points, Q.card = 4 ∧
      ((D.filter (Q ⊆ ·)).card = 0 ∨ 3 ≤ (D.filter (Q ⊆ ·)).card) := by
  by_contra no
  have h := fourth_penalty_bound D sz bal
  have zero : (∑ Q ∈ (univ : Points).powersetCard 4,
      (((incidence D Q : ℤ)-1)*((incidence D Q : ℤ)-2))/2) = 0 := by
    apply sum_eq_zero
    intro Q hQ
    have c := (mem_powersetCard.mp hQ).2
    have h1 : incidence D Q ≠ 0 := fun hz => no ⟨Q,c,Or.inl hz⟩
    have h2 : ¬ 3 ≤ incidence D Q := fun hz => no ⟨Q,c,Or.inr hz⟩
    have cases : incidence D Q = 1 ∨ incidence D Q = 2 := by omega
    rcases cases with e | e <;> simp [e]
  omega

#print axioms fourth_penalty_bound
#print axioms fourth_unbalanced
end Design16.FourthOrder
