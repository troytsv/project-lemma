module

public import Mills018.Completion.Weighted27

@[expose] public section

open Finset L14 Mills018.Threshold.TenLinear
namespace Mills018.Threshold.End27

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

/-- With just one double intersection, at most one pair of vertices
is counted twice, even after restricting to a subset H. -/
private theorem pairs_twice (s : Finset Edge) (H a b : Edge)
    (ha : a ∈ s) (twice : (a ∩ b).card = 2)
    (onlyPair : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → 2 ≤ (p ∩ q).card →
      (p = a ∧ q = b) ∨ (p = b ∧ q = a)) :
    (∑ p ∈ s, ((p ∩ H).card).choose 2) ≤ H.card.choose 2 + 1 := by
  classical
  let pairs (p : Edge) := (p ∩ H).powersetCard 2
  let keep (p : Edge) := if p = a then (pairs p).erase (a ∩ b) else pairs p
  have sub (p) : keep p ⊆ pairs p := by
    unfold keep
    split <;> first | exact erase_subset _ _ | exact Subset.rfl
  have notKept : a ∩ b ∉ keep a := by simp [keep]
  have disj : (s : Set Edge).PairwiseDisjoint keep := by
    intro p hp q hq ne
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨subp,size⟩ := mem_powersetCard.mp (sub p ht)
    obtain ⟨subq,_⟩ := mem_powersetCard.mp (sub q ht')
    have incl : t ⊆ p ∩ q := fun _ hi =>
      mem_inter.mpr ⟨(mem_inter.mp (subp hi)).1,(mem_inter.mp (subq hi)).1⟩
    have upper := card_le_card incl
    rw [size] at upper
    rcases onlyPair p hp q hq ne upper with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have eq := eq_of_subset_of_card_le incl (by omega)
      exact notKept (eq ▸ ht)
    · rw [inter_comm] at incl
      have eq := eq_of_subset_of_card_le incl (by omega)
      exact notKept (eq ▸ ht')
  have inside : s.biUnion keep ⊆ H.powersetCard 2 := by
    intro t ht
    obtain ⟨p,_,ht⟩ := mem_biUnion.mp ht
    exact powersetCard_mono inter_subset_right (sub p ht)
  have card := card_le_card inside
  rw [card_biUnion disj,card_powersetCard] at card
  have one (p : Edge) (_ : p ∈ s) :
      ((p ∩ H).card).choose 2 ≤ (keep p).card + (if p = a then 1 else 0) := by
    rw [← card_powersetCard]
    change (pairs p).card ≤ _
    by_cases eq : p = a
    · simp only [keep,eq,ite_true,card_erase_eq_ite]
      split <;> omega
    simp [keep,eq]
  have h := sum_le_sum one
  simp only [sum_add_distrib, sum_ite_eq',ha,ite_true] at h
  omega

/-- Even one pair meeting twice is too few. The excess forces at
least eight sites of degree one or four in total. -/
theorem single_double_impossible (s : Finset Edge) (ten : s.card = 10)
    (four : ∀ p ∈ s, p.card = 4) (hi : Intersecting s)
    (bounds : ∀ i, 1 ≤ fourDegree s i ∧ fourDegree s i ≤ 4)
    (a b : Edge) (ha : a ∈ s) (hb : b ∈ s) (ne : a ≠ b) (twice : (a ∩ b).card = 2)
    (onlyPair : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → 2 ≤ (p ∩ q).card →
      (p = a ∧ q = b) ∨ (p = b ∧ q = a)) : False := by
  classical
  let c := countDegree (fourDegree s)
  have pairlower (p q : Edge) (hp : p ∈ s) (hq : q ∈ s) :
      1 + (if p = a ∧ q = b then 1 else 0) + (if p = b ∧ q = a then 1 else 0) +
      (if p = q then 3 else 0) ≤ (p ∩ q).card := by
    have h := card_pos.mpr (hi p hp q hq)
    by_cases same : p = q
    · subst q
      rw [inter_self,four p hp]
      split_ifs <;> grind
    by_cases ab : p = a ∧ q = b
    · rw [ab.1,ab.2,twice]
      simp [ne]
    by_cases ba : p = b ∧ q = a
    · rw [ba.1,ba.2,inter_comm,twice]
      simp [ne.symm]
    simpa only [ite_eq_right ab,ite_eq_right ba,ite_eq_right same,add_zero] using Nat.succ_le_of_lt h
  have prof (p : Edge) (hp : p ∈ s) :
      c p 1 + c p 2 + c p 3 + c p 4 = 4 ∧
      13 + (if p = a then 1 else 0) + (if p = b then 1 else 0) ≤
      c p 1 + 2*c p 2 + 3*c p 3 + 4*c p 4 := by
    have ⟨e,f⟩ := vertex_profile (fourDegree s) p bounds
    refine ⟨e.trans (four p hp),?_⟩
    change _ ≤ countDegree _ _ _ + 2*countDegree _ _ _ + 3*countDegree _ _ _ + 4*countDegree _ _ _
    rw [f]
    have expand (i : Fin 14) : fourDegree s i = ∑ q ∈ s, if i ∈ q then 1 else 0 := by
      rw [← sum_filter]; simp [fourDegree]
    simp_rw [expand]
    rw [sum_comm]
    simp only [sum_ite_mem, sum_const, Nat.nsmul_eq_mul, mul_one]
    have low := sum_le_sum (s := s) (fun q hq => pairlower p q hp hq)
    by_cases pa : p = a <;> by_cases pb : p = b <;>
      simp [pa,pb,ne,ne.symm,sum_add_distrib,ten,ha,hb,hp] at low ⊢ <;> omega
  have sumc (j : ℕ) : (∑ p ∈ s, c p j) = j*c univ j := incidence_count s j
  have count14 : c univ 1 + c univ 2 + c univ 3 + c univ 4 = 14 := by
    simpa [c] using (vertex_profile (fourDegree s) univ bounds).1
  have count40 := sum_const_nat (s := s) fun p hp => (prof p hp).1
  have total := sum_le_sum (s := s) fun p hp => (prof p hp).2
  simp only [sum_add_distrib, ← mul_sum, sumc, ten, sum_const, smul_eq_mul,
    sum_ite_eq',ha,hb,ite_true] at count40 total
  let H : Edge := univ.filter fun i => fourDegree s i = 4
  have eq (p : Edge) : (p ∩ H).card = c p 4 := by
    congr 1
    ext i
    simp [H]
  have high : H.card = c univ 4 := rfl
  have pairs := pairs_twice s H a b ha twice onlyPair
  simp only [eq,high] at pairs
  have cuts (p : Edge) (hp : p ∈ s) :
      c p 4 + c p 1 ≤ (c p 4).choose 2 + 1 ∧
      2*c p 4 ≤ (c p 4).choose 2 + 3 := by
    obtain ⟨e,lo⟩ := prof p hp
    have small : c p 4 ≤ 4 := by omega
    interval_cases h : c p 4 <;> norm_num [Nat.choose] <;> omega
  have firstCut := sum_le_sum (s := s) fun p hp => (cuts p hp).1
  have secondCut := sum_le_sum (s := s) fun p hp => (cuts p hp).2
  simp only [sum_add_distrib,← mul_sum,sumc,sum_const,smul_eq_mul,ten] at firstCut secondCut
  have lower : 8 ≤ c univ 1 + c univ 4 := by omega
  have upper : c univ 4 ≤ 10 := by omega
  interval_cases c univ 4 <;> norm_num [Nat.choose] at pairs <;> omega

end Mills018.Threshold.End27
