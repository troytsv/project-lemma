module

public import Lemma039.Estimate
public import Lemma039.Rounding
public import Lemma039.Six

@[expose] public section

open LatinRectangle LatinPhase Finset
noncomputable section
namespace LatinSelect

private theorem whole_distance {k n : ℕ} (L : Rectangle k n) (x y : Fin n) :
    ∃ z : ℤ, distance L x y = z := by
  refine ⟨∑ i, |((L.pos i x).val : ℤ) - (L.pos i y).val|, ?_⟩
  simp [distance, Int.cast_sum, Int.cast_abs]

/-- The actual row distance is integral, while 16·19/3 is not. -/
private theorem third_gap (L : Rectangle 16 18) (x y : Fin 18) :
    (1:ℚ)/3 ≤ |distance L x y - center 16 18| := by
  obtain ⟨z,hz⟩ := whole_distance L x y
  rw [hz]
  norm_num [center]
  by_cases h : z ≤ 101
  · have h' : (z:ℚ) ≤ 101 := by exact_mod_cast h
    linarith only [h', neg_le_abs ((z:ℚ) - 304/3)]
  · have h' : (102:ℚ) ≤ z := by exact_mod_cast (show 102 ≤ z by omega)
    linarith only [h', le_abs_self ((z:ℚ) - 304/3)]

theorem finite_gap (L : Rectangle 16 18) : 51 ≤ imbalance L := by
  let f := fun x y : Fin 18 =>
    if x < y then |distance L x y - center 16 18| else 0
  have h : ∑ x : Fin 18, ∑ y : Fin 18, ((1:ℚ)/3 - if y = x then 1/3 else 0) ≤
      ∑ x : Fin 18, ∑ y : Fin 18, (f x y + f y x) := by
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    rcases lt_trichotomy x y with hx|rfl|hy
    · simpa [f,hx,hx.not_gt,hx.ne'] using third_gap L x y
    · simp [f]
    · simpa [f,hy,hy.not_gt,hy.ne] using third_gap L y x
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true,sum_add_distrib] at h
  have hs : (∑ x, ∑ y, f y x) = ∑ y, ∑ x, f y x := sum_comm
  rw [hs] at h
  change 51 ≤ ∑ x, ∑ y, f x y
  norm_num at h
  linarith only [h]

/-- m=3,D=0,p=5 excludes substituting a pointwise upper bound for
(14), even allowing an added 1/200. At p=7 the divisibility obstruction
alone disappears. Neither control says anything against (14). -/
theorem finite_failure :
    B 3 = 8 ∧ B 3 * ((5-1)/2) = 16 ∧ 3^2 * ((5-1)/2 : ℕ) = 18 ∧
    Nonempty (Rectangle 16 18) ∧
    (∀ L : Rectangle 16 18, (1:ℝ)/200 < score L) ∧
    center (B 3 * ((7-1)/2)) (3^2 * ((7-1)/2)) = 224 := by
  have h : B 3 = 8 := by
    have he := B_product (m:=3) (by decide)
    rw [Nat.prime_three.primeFactors] at he
    norm_num at he
    exact_mod_cast he
  rw [h]
  refine ⟨rfl,rfl,rfl,has_rectangle (by decide) (by decide),?_,by norm_num [center]⟩
  intro L
  have hx : (51:ℝ) ≤ (imbalance L:ℝ) := by exact_mod_cast finite_gap L
  unfold score
  norm_num
  linarith only [hx]

/-- On the integer quotient 24/(1/2) the strict choice needs a
    further class. A plain ceiling is adequate for weak membership. -/
theorem integer_rounding :
    ⌈(B 6:ℝ)/(1/2)⌉₊ = 48 ∧ ⌊(B 6:ℝ)/(1/2)⌋₊ + 1 = 49 ∧
    (B 6:ℝ)/48 = 1/2 ∧ (B 6:ℝ)/49 < 1/2 := by
  rw [genuine_six.1]
  norm_num

end LatinSelect
end
