module

public import Mills018.Completion.TenPairs

@[expose] public section

open Finset L14 Mills018.Threshold.TenLinear
namespace Mills018.Threshold.End27

/-- At most one repeated pair is affordable. Two different repeated
pairs with a common end spend at least 200/3 plus a third of its own
deficit, which in turn is at least 15. -/
private theorem unique_repeat (F : Finset Edge) (w : Edge → ℝ)
    (pos : ∀ p ∈ F, 0 ≤ 100 - w p) (budget : (∑ p ∈ F, (100-w p)) ≤ 70)
    (pay : ∀ p ∈ F, ∀ q ∈ F, p ≠ q →
        (((p ∩ q).card : ℝ) - 1)*w q ≤ 3*(100-w p))
    (a b : Edge) (ha : a ∈ F) (hb : b ∈ F) (ne : a ≠ b) (double : 2 ≤ (a ∩ b).card) :
    (a ∩ b).card = 2 ∧
    ∀ p ∈ F, ∀ q ∈ F, p ≠ q → 2 ≤ (p ∩ q).card →
      (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
  have cost (p q) (hp : p ∈ F) (hq : q ∈ F) (neq : p ≠ q) (m : ℝ)
      (h : m + 1 ≤ ((p ∩ q).card : ℝ)) : m * w q ≤ 3*(100-w p) := by
    have hq' := (single_le_sum pos hq).trans budget
    exact (mul_le_mul_of_nonneg_right (by linarith : m ≤ ((p ∩ q).card : ℝ)-1)
      (by linarith : 0 ≤ w q)).trans (pay p hp q hq neq)
  have payOne (p q) (hp : p ∈ F) (hq : q ∈ F) (neq : p ≠ q)
      (h : 2 ≤ (p ∩ q).card) : w q ≤ 3*(100-w p) := by
    simpa using cost p q hp hq neq 1 (by norm_num; exact_mod_cast h)
  have ab : 100 - w a + (100 - w b) ≤ 70 := by
    have sub : ({a,b} : Finset Edge) ⊆ F := by simp [insert_subset_iff, ha,hb]
    simpa only [sum_pair ne] using (sum_le_sum_of_subset_of_nonneg sub (fun p hp _ => pos p hp)).trans budget
  have ab1 := payOne a b ha hb ne double
  have ba1 := payOne b a hb ha ne.symm (by rw [inter_comm]; exact double)
  constructor
  · by_contra fail
    have large : (3 : ℝ) ≤ (a ∩ b).card := by exact_mod_cast (show 3 ≤ (a ∩ b).card by omega)
    linarith [cost a b ha hb ne 2 (by linarith),cost b a hb ha ne.symm 2 (by rw [inter_comm]; linarith)]
  have ends (p q) (hp : p ∈ F) (hq : q ∈ F) (neq : p ≠ q)
      (h : 2 ≤ (p ∩ q).card) : p = a ∨ p = b := by
    by_contra! fail
    obtain ⟨pa,pb⟩ := fail
    have three : ({a,b,p} : Finset Edge) ⊆ F := by simp [insert_subset_iff, ha,hb,hp]
    have tot := (sum_le_sum_of_subset_of_nonneg three (fun x hx _ => pos x hx)).trans budget
    simp only [sum_insert (by simp [ne,pa.symm] : a ∉ ({b,p} : Finset Edge)),sum_pair pb.symm] at tot
    have payp := payOne p q hp hq neq h
    by_cases qa : q = a
    · subst q
      linarith
    by_cases qb : q = b
    · subst q
      linarith
    have four : ({a,b,p,q} : Finset Edge) ⊆ F := by simp [insert_subset_iff,ha,hb,hp,hq]
    have all := (sum_le_sum_of_subset_of_nonneg four (fun x hx _ => pos x hx)).trans budget
    rw [sum_insert (by simp [ne,pa.symm,Ne.symm qa] : a ∉ ({b,p,q} : Finset Edge)),
      sum_insert (by simp [pb.symm,Ne.symm qb] : b ∉ ({p,q} : Finset Edge)),sum_pair neq] at all
    linarith [pos q hq]
  intro p hp q hq neq rep
  have left := ends p q hp hq neq rep
  have right := ends q p hq hp neq.symm (by rw [inter_comm]; exact rep)
  grind

theorem no_ten (s : Finset Edge) (w : Edge → ℝ)
    (hi : Intersecting s) (hw : ∀ p ∈ s, 0 ≤ w p)
    {W : ℝ} (mass : (∑ p ∈ s, w p) = W) (hwgt : 1320 ≤ W) (cap : ∀ i, load s w i ≤ 405)
    (ten : (s.filter fun p => p.card = 4).card = 10) :
    False := by
  classical
  let F := s.filter fun p => p.card = 4
  change F.card = 10 at ten
  have member {p : Edge} (hp : p ∈ F) : p ∈ s ∧ p.card = 4 := mem_filter.mp hp
  obtain ⟨rank, weightMax, fourMass⟩ := normalized_four_bounds s w hi hw mass hwgt cap
  change ∀ p ∈ F, w p ≤ 100 at weightMax
  change 930 ≤ ∑ p ∈ F, w p at fourMass
  have bounds : ∀ i, 1 ≤ fourDegree F i ∧ fourDegree F i ≤ 4 := by
    intro i
    constructor
    · by_contra! h
      have none (p) (hp : p ∈ s) (mem : i ∈ p) : p.card ≠ 4 := by
        intro size
        have found : p ∈ F.filter (fun q => i ∈ q) := mem_filter.mpr ⟨mem_filter.mpr ⟨hp,size⟩, mem⟩
        have positive := card_pos.mpr ⟨p,found⟩
        change (F.filter fun p => i ∈ p).card < 1 at h
        omega
      let rest : Edge := univ.erase i
      have restSize : rest.card = 13 := by simp [rest, card_erase_of_mem]
      have hits (p) (hp : p ∈ s) : 4 ≤ (rest ∩ p).card := by
        have eq : rest ∩ p = p.erase i := by ext x; simp [rest]
        rw [eq]
        by_cases mem : i ∈ p
        · rw [card_erase_of_mem mem]
          have := none p hp mem
          have := rank p hp
          omega
        · simpa only [erase_eq_of_notMem mem] using rank p hp
      have upper := sumLoadsCap s w 405 cap rest
      rw [sumLoadsOn,restSize] at upper
      have low := sum_le_sum (s := s) fun p hp =>
        mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ (rest ∩ p).card by exact_mod_cast hits p hp) (hw p hp)
      rw [← mul_sum,mass] at low
      norm_num at upper
      linarith
    · let star := F.filter fun p => i ∈ p
      have loss : (∑ p ∈ star, (100-w p)) ≤ 70 := by
        have sub : star ⊆ F := filter_subset _ _
        have h := sum_le_sum_of_subset_of_nonneg (f := fun q => 100-w q) sub
          (fun p hp _ => sub_nonneg.mpr (weightMax p hp))
        simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,ten] at h ⊢
        norm_num at h
        linarith
      simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at loss
      have sub : star ⊆ s.filter (fun p => i ∈ p) := by
        intro p hp
        obtain ⟨hF,hi⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨(member hF).1,hi⟩
      have upper := sum_le_sum_of_subset_of_nonneg sub (fun p hp _ => hw p (mem_filter.mp hp).1)
      have cost := cap i
      rw [load, ← sum_filter] at cost
      change star.card ≤ 4
      by_contra! bad
      have five : (5:ℝ) ≤ star.card := by exact_mod_cast (show 5 ≤ star.card by omega)
      linarith
  have sub : F ⊆ s := filter_subset _ _
  have hrank : ∀ p ∈ F, p.card = 4 := fun p hp => (member hp).2
  by_cases linear : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → (p ∩ q).card = 1
  · exact ten_linear_impossible F ten hrank linear bounds
  push Not at linear
  obtain ⟨a,ha,b,hb,ne,bad⟩ := linear
  have two : 2 ≤ (a ∩ b).card := by
    have lower := card_pos.mpr (hi a (sub ha) b (sub hb))
    omega
  have budget : ∑ p ∈ F, (100-w p) ≤ 70 := by
    rw [sum_sub_distrib,sum_const,ten,nsmul_eq_mul]
    norm_num
    linarith
  have pay (p) (hp : p ∈ F) (q) (hq : q ∈ F) (neq : p ≠ q) :
      (((p ∩ q).card : ℝ) - 1)*w q ≤ 3*(100-w p) := by
    let cost (r : Edge) := (((p ∩ r).card : ℝ) - 1) * w r
    have nonneg (r) (hr : r ∈ s.erase p) : 0 ≤ cost r := by
      have hr' := (mem_erase.mp hr).2
      have atLeast : (1:ℝ) ≤ (p ∩ r).card := by exact_mod_cast card_pos.mpr (hi p (sub hp) r hr')
      exact mul_nonneg (sub_nonneg.mpr atLeast) (hw r hr')
    have single := single_le_sum (f := cost) nonneg (mem_erase.mpr ⟨neq.symm,sub hq⟩)
    have edge := sumLoadsCap s w 405 cap p
    rw [edgeLoadOverlap s w W mass p (sub hp)] at edge
    change W + ((p.card:ℝ)-1)*w p + ∑ r ∈ s.erase p, cost r ≤ _ at edge
    norm_num [hrank p hp] at edge
    change cost q ≤ _
    linarith
  obtain ⟨twice,onlyPair⟩ := unique_repeat F w (fun p hp => sub_nonneg.mpr (weightMax p hp))
    budget pay a b ha hb ne two
  exact single_double_impossible F ten hrank (hi.mono sub) bounds a b ha hb ne twice onlyPair

end Mills018.Threshold.End27
