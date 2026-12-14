module

public import Mills018.Threshold.Capacity111
public import Mathlib.Data.Finset.Powerset

@[expose] public section

open Finset L14
namespace Mills018.Threshold.TenLinear

def fourDegree (s : Finset Edge) (i : Fin 14) := (s.filter fun p => i ∈ p).card

private def countDegree (d : Fin 14 → ℕ) (p : Edge) (j : ℕ) :=
  (p.filter fun i => d i = j).card

private theorem count_sum (d : Fin 14 → ℕ) (p : Edge) (j : ℕ) :
    countDegree d p j = ∑ i ∈ p, if d i = j then 1 else 0 := by
  rw [← sum_filter]
  simp [countDegree]

private theorem vertex_profile (d : Fin 14 → ℕ) (p : Edge)
    (bounds : ∀ i, 1 ≤ d i ∧ d i ≤ 4) :
    countDegree d p 1 + countDegree d p 2 + countDegree d p 3 + countDegree d p 4 = p.card ∧
    countDegree d p 1 + 2*countDegree d p 2 + 3*countDegree d p 3 + 4*countDegree d p 4 =
      ∑ i ∈ p, d i := by
  simp only [count_sum, mul_sum, ← sum_add_distrib]
  constructor
  · rw [card_eq_sum_ones]
    apply sum_congr rfl
    intro i _
    obtain h1|h2|h3|h4 : d i = 1 ∨ d i = 2 ∨ d i = 3 ∨ d i = 4 := by
      have := bounds i; omega
    all_goals simp_all
  · apply sum_congr rfl
    intro i _
    obtain h1|h2|h3|h4 : d i = 1 ∨ d i = 2 ∨ d i = 3 ∨ d i = 4 := by
      have := bounds i; omega
    all_goals simp_all

private theorem incidence_count (s : Finset Edge) (j : ℕ) :
    (∑ p ∈ s, countDegree (fourDegree s) p j) = j*countDegree (fourDegree s) univ j := by
  classical
  let X : Edge := univ.filter fun i => fourDegree s i = j
  have h (p : Edge) : countDegree (fourDegree s) p j = (X ∩ p).card := by
    unfold countDegree
    apply congrArg Finset.card
    ext i
    simp [X,and_comm]
  calc
    _ = ∑ p ∈ s, ∑ i ∈ X, if i ∈ p then 1 else 0 := by simp [h, sum_ite_mem]
    _ = ∑ i ∈ X, fourDegree s i := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp [fourDegree]
    _ = _ := by
      rw [sum_const_nat (m := j) (fun i hi => (mem_filter.mp hi).2)]
      simp [countDegree,mul_comm]

private theorem pairs_once (s : Finset Edge) (H : Edge)
    (linear : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → (p ∩ q).card = 1) :
    (∑ p ∈ s, ((p ∩ H).card).choose 2) ≤ H.card.choose 2 := by
  classical
  let pairs (p : Edge) := (p ∩ H).powersetCard 2
  have disj : (s : Set Edge).PairwiseDisjoint pairs := by
    intro p hp q hq ne
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨subp,size⟩ := mem_powersetCard.mp ht
    obtain ⟨subq,_⟩ := mem_powersetCard.mp ht'
    have incl : t ⊆ p ∩ q := fun _ hi =>
      mem_inter.mpr ⟨(mem_inter.mp (subp hi)).1,(mem_inter.mp (subq hi)).1⟩
    have upper := card_le_card incl
    rw [size,linear p hp q hq ne] at upper
    omega
  have sub : s.biUnion pairs ⊆ H.powersetCard 2 := by
    intro t ht
    obtain ⟨p,_,ht⟩ := mem_biUnion.mp ht
    exact powersetCard_mono inter_subset_right ht
  have card := card_le_card sub
  simpa [card_biUnion disj, pairs, card_powersetCard] using card

/-- Ten pairwise singly intersecting four-subsets cannot have all fourteen
vertices of degrees one through four. -/
theorem ten_linear_impossible (s : Finset Edge) (ten : s.card = 10)
    (four : ∀ p ∈ s, p.card = 4)
    (linear : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → (p ∩ q).card = 1)
    (bounds : ∀ i, 1 ≤ fourDegree s i ∧ fourDegree s i ≤ 4) : False := by
  classical
  let c := countDegree (fourDegree s)
  have lineSum (p : Edge) (hp : p ∈ s) : (∑ i ∈ p, fourDegree s i) = 13 := by
    have expand (i : Fin 14) : fourDegree s i = ∑ q ∈ s, if i ∈ q then 1 else 0 := by
      rw [← sum_filter]; simp [fourDegree]
    simp_rw [expand]
    rw [sum_comm]
    simp only [sum_ite_mem, sum_const, Nat.nsmul_eq_mul, mul_one]
    rw [← sum_erase_add s _ hp]
    have unit (q) (hq : q ∈ s.erase p) : (p ∩ q).card = 1 :=
      linear p hp q (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm
    rw [sum_const_nat unit, card_erase_of_mem hp, ten, inter_self, four p hp]
  have prof (p : Edge) (hp : p ∈ s) :
      c p 1 + c p 2 + c p 3 + c p 4 = 4 ∧
      c p 1 + 2*c p 2 + 3*c p 3 + 4*c p 4 = 13 := by
    simpa only [c, four p hp, lineSum p hp] using vertex_profile (fourDegree s) p bounds
  have profiles (p : Edge) (hp : p ∈ s) :
      (c p 1 = 1 ∧ c p 2 = 0 ∧ c p 4 = 3) ∨
      (c p 1 = 0 ∧ c p 2 = 1 ∧ c p 4 = 2) ∨
      (c p 1 = 0 ∧ c p 2 = 0 ∧ c p 4 = 1) := by
    obtain ⟨a,b⟩ := prof p hp
    omega
  have sumc (j : ℕ) : (∑ p ∈ s, c p j) = j*c univ j := incidence_count s j
  have count14 : c univ 1 + c univ 2 + c univ 3 + c univ 4 = 14 := by
    simpa [c] using (vertex_profile (fourDegree s) univ bounds).1
  have count40 := sum_const_nat (s := s) fun p hp => (prof p hp).1
  have count130 := sum_const_nat (s := s) fun p hp => (prof p hp).2
  simp only [sum_add_distrib, ← mul_sum, sumc, ten] at count40 count130
  have twos := sum_le_sum (s := s) (g := fun _ => 1) (f := fun p => c p 2) (by
    intro p hp
    rcases profiles p hp with h|h|h <;> omega)
  simp only [sumc, sum_const, Nat.nsmul_eq_mul, ten, mul_one] at twos
  let H : Edge := univ.filter fun i => fourDegree s i = 4
  have eq (p : Edge) : (p ∩ H).card = c p 4 := by
    congr 1
    ext i
    simp [H]
  have high : H.card = c univ 4 := rfl
  have pairs := pairs_once s H linear
  simp only [eq,high] at pairs
  have lower : (∑ p ∈ s, (3*c p 1 + c p 2)) ≤ ∑ p ∈ s, (c p 4).choose 2 := by
    apply sum_le_sum
    intro p hp
    rcases profiles p hp with ⟨a,b,k⟩|⟨a,b,k⟩|⟨a,b,k⟩ <;> rw [a,b,k] <;> decide
  have charge := lower.trans pairs
  simp only [sum_add_distrib, ← mul_sum, sumc] at charge
  have vals : c univ 4 = 4 ∨ c univ 4 = 5 := by omega
  rcases vals with a|a <;> rw [a] at charge <;> norm_num [Nat.choose] at charge <;> omega


private def planeLine : Fin 10 → Edge := ![{1,4,7,10},{0,4,5,6},{3,4,9,11},{2,4,8,12},{0,1,2,3},{1,6,9,12},{1,5,8,11},{0,10,11,12},{3,6,8,10},{2,5,9,10}]
private def column (i : Fin 14) := (univ.filter fun a : Fin 10 => i ∈ planeLine a).card

-- Dropping the positive-degree hypothesis admits an actual family.
set_option maxRecDepth 8000 in
example : (∀ a, (planeLine a).card = 4) ∧
    (∀ a b, a ≠ b → (planeLine a ∩ planeLine b).card = 1) ∧
    (∀ i, column i ≤ 4) ∧ column 13 = 0 := by decide
end Mills018.Threshold.TenLinear
