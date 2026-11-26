import PencilWordDistances
import PencilNineMarginals

/-! The degree-two Delsarte bound and its equality conditions for four ternary coordinates. -/
namespace CoverForty.PencilRows
open Finset

abbrev TwoDistances (W : Finset Word) := ∀ w ∈ W, ∀ v ∈ W, w ≠ v →
  (univ.filter (fun j => w j = v j)).card = 1 ∨ (univ.filter (fun j => w j = v j)).card = 2

private def symbolScore (a b : Fin 3) : ℤ := if a = b then 2 else -1
private abbrev Feature := (Fin 4 × Fin 4) × (Fin 3 × Fin 3)
private def feature (t : Feature) (w : Word) : ℤ :=
  if t.1.1 < t.1.2 then symbolScore (w t.1.1) t.2.1 * symbolScore (w t.1.2) t.2.2 else 0

private theorem feature_inner (w v : Word) :
    ∑ t, feature t w * feature t v =
      9 * ∑ i : Fin 4, ∑ j : Fin 4, if i < j then
        (if w i = v i then (2:ℤ) else -1) * (if w j = v j then (2:ℤ) else -1) else 0 := by
  have dot : ∀ a b : Fin 3, ∑ c, symbolScore a c * symbolScore b c =
      3 * (if a = b then 2 else -1 : ℤ) := by decide +kernel
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : i < j
  · simp only [feature,h,ite_true]
    have rearrange (a b : Fin 3) :
        symbolScore (w i) a * symbolScore (w j) b * (symbolScore (v i) a * symbolScore (v j) b) =
        (symbolScore (w i) a * symbolScore (v i) a) * (symbolScore (w j) b * symbolScore (v j) b) := by ring
    simp_rw [rearrange,← mul_sum,dot,← sum_mul,dot]
    ring
  · simp [feature,h]

private theorem evaluated_inner (W : Finset Word) (dist : TwoDistances W)
    {w v : Word} (hw : w ∈ W) (hv : v ∈ W) :
    ∑ t, feature t w * feature t v = if w = v then 216 else -27 := by
  rw [feature_inner]
  by_cases eq : w = v
  · subst v
    simp only [↓reduceIte]
    decide
  · rw [ite_eq_right eq]
    let g (j : Fin 4) := decide (w j = v j)
    have hcount : (univ.filter (fun j => g j = true)).card = 1 ∨
        (univ.filter (fun j => g j = true)).card = 2 := by simpa [g] using dist w hw v hv eq
    have calcGram : ∀ f : Fin 4 → Bool,
        ((univ.filter (fun j => f j = true)).card = 1 ∨ (univ.filter (fun j => f j = true)).card = 2) →
        9 * (∑ i : Fin 4, ∑ j : Fin 4, if i < j then
          (if f i then (2:ℤ) else -1) * (if f j then (2:ℤ) else -1) else 0) = -27 := by decide +kernel
    simpa [g] using calcGram g hcount

private def moment (W : Finset Word) (t : Feature) : ℤ := ∑ w ∈ W, feature t w

/-- The degree-two Krawtchouk polynomial takes the same value at distances 2 and 3. -/
private theorem sum_squares (W : Finset Word) (dist : TwoDistances W) :
    ∑ t, (moment W t)^2 = 27*(W.card:ℤ)*(9-W.card) := by
  have expand (t : Feature) :
      (moment W t)^2 = ∑ w ∈ W, ∑ v ∈ W, feature t w * feature t v := by
    simp [moment,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
  simp_rw [expand]
  rw [sum_comm]
  have gram (w : Word) (hw : w ∈ W) :
      ∑ t, ∑ v ∈ W, feature t w * feature t v = 243 - 27*(W.card:ℤ) := by
    rw [sum_comm]
    calc _ = ∑ v ∈ W, ((if w = v then 243 else 0) - 27 : ℤ) := by
           apply sum_congr rfl; intro v hv
           rw [evaluated_inner W dist hw hv]; split_ifs <;> decide
         _ = _ := by simp [sum_sub_distrib,hw,mul_comm]
  rw [sum_congr rfl gram]
  simp only [sum_const,nsmul_eq_mul]
  ring

theorem two_distance_card_le_nine (W : Finset Word) (dist : TwoDistances W) : W.card ≤ 9 := by
  have pos : 0 ≤ ∑ t, (moment W t)^2 := sum_nonneg (fun t _ => sq_nonneg _)
  rw [sum_squares W dist] at pos
  by_contra! h
  have h1 : (0:ℤ) < 27 * (W.card : ℤ) := by omega
  have h2 : (9:ℤ) - W.card < 0 := by omega
  exact (not_lt_of_ge pos) (mul_neg_of_pos_of_neg h1 h2)

private theorem moment_counts (W : Finset Word) {i j : Fin 4} (order : i < j) (a b : Fin 3) :
    moment W ((i,j),(a,b)) = 9*(wordJoint W i j a b : ℤ) -
      3*(wordMarginal W i a : ℤ) - 3*(wordMarginal W j b : ℤ) + W.card := by
  have cell (w : Word) : feature ((i,j),(a,b)) w =
      9*(if w i = a ∧ w j = b then 1 else 0) -
      3*(if w i = a then 1 else 0) - 3*(if w j = b then 1 else 0) + 1 := by
    by_cases u : w i = a <;> by_cases v : w j = b <;> simp [feature,order,symbolScore,u,v]
  simp only [moment,cell,sum_add_distrib,sum_sub_distrib,← mul_sum]
  simp [wordMarginal,wordJoint]

private theorem moment_size (W : Finset Word) (dist : TwoDistances W) (t : Feature) :
    (moment W t)^2 ≤ 27*(W.card:ℤ)*(9-W.card) := by
  rw [← sum_squares W dist]
  exact single_le_sum (s := univ) (f := fun u => (moment W u)^2) (fun _ _ => sq_nonneg _) (mem_univ t)

theorem nine_word_equality (W : Finset Word) (dist : TwoDistances W) (size : W.card = 9) :
    NineMarginalEquality W := by
  have ordered {i j : Fin 4} (h : i < j) (a b : Fin 3) :
      3*(wordJoint W i j a b : ℤ) = wordMarginal W i a + (wordMarginal W j b : ℤ) - 3 := by
    have z := moment_size W dist ((i,j),(a,b))
    rw [size] at z
    norm_num at z
    have eq := moment_counts W h a b
    rw [size] at eq
    omega
  intro i j ne a b
  rcases lt_or_gt_of_ne ne with h | h
  · exact ordered h a b
  · have swap : wordJoint W i j a b = wordJoint W j i b a := by simp [wordJoint,and_comm]
    rw [swap]
    linarith [ordered h b a]

theorem eight_no_cross_partition (W : Finset Word) (dist : TwoDistances W) (size : W.card = 8)
    {i j : Fin 4} (ne : i ≠ j) (a b : Fin 3)
    (cover : ∀ w ∈ W, w i = a ∨ w j = b) (sep : ∀ w ∈ W, w i = a → w j ≠ b) : False := by
  have cap {s t : Fin 4} (order : s < t) (u v : Fin 3)
      (zero : wordJoint W s t u v = 0) (total : wordMarginal W s u + wordMarginal W t v = 8) : False := by
    have bound := moment_size W dist ((s,t),(u,v))
    have m := moment_counts W order u v
    have tt : (wordMarginal W s u : ℤ) + (wordMarginal W t v : ℤ) = 8 := by exact_mod_cast total
    rw [zero,size] at m
    rw [size] at bound
    have val : moment W ((s,t),(u,v)) = -16 := by omega
    rw [val] at bound
    norm_num at bound
  let A := W.filter fun w => w i = a
  let C := W.filter fun w => w j = b
  have dis : Disjoint A C := disjoint_left.mpr (fun w h h' =>
    sep w (mem_filter.mp h).1 (mem_filter.mp h).2 (mem_filter.mp h').2)
  have all : A ∪ C = W := by
    ext w
    simp only [A,C,mem_union,mem_filter]
    grind
  have total := card_union_of_disjoint dis
  rw [all,size] at total
  have z : wordJoint W i j a b = 0 := by
    apply card_eq_zero.mpr; apply filter_false_of_mem
    exact fun w hw h => sep w hw h.1 h.2
  rcases lt_or_gt_of_ne ne with h | h
  · exact cap h a b z total.symm
  · apply cap h b a
    · simpa [wordJoint,and_comm] using z
    · simpa [wordMarginal,Nat.add_comm,A,C] using total.symm

#print axioms two_distance_card_le_nine
#print axioms nine_word_equality
#print axioms eight_no_cross_partition
end CoverForty.PencilRows
