module

public import Lemma039.LatinSCLocal

@[expose] public section

namespace LatinStrict

/-- Combine the two strip estimates and the equal-base contribution. -/
theorem final_price {m p C t X : ℝ}
    (hm : 0 ≤ m) (hp : 0 ≤ p) (hc : 0 ≤ C) (ht : 0 ≤ t)
    (q : 2*p ≤ 5*t) (b : m^2 ≤ 3*C) (g : m*C^2 ≤ p)
    (l : m*X ≤ 8400000*p^2) :
    m*p*(C*(4*t*(10000*C)^2+8*X)+4*t^2*(2*m)) ≤ 2^32*C*t^3 := by
  have hq : 0 ≤ 2*p := mul_nonneg (by norm_num) hp
  have thin : m*p*(C*(4*t*(10000*C)^2)) ≤ 2500000000*C*t^3 := by
    calc
      _ = 400000000*(C*t)*(m*C^2*p) := by ring
      _ ≤ 400000000*(C*t)*(p*p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g hp) (by positivity)
      _ = 100000000*(C*t)*(2*p)^2 := by ring
      _ ≤ 100000000*(C*t)*(5*t)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq q 2) (by positivity)
      _ = 2500000000*C*t^3 := by ring
  have localTerm : m*p*(C*(8*X)) ≤ 1050000000*C*t^3 := by
    calc
      _ = 8*p*C*(m*X) := by ring
      _ ≤ 8*p*C*(8400000*p^2) := mul_le_mul_of_nonneg_left l (by positivity)
      _ = 8400000*C*(2*p)^3 := by ring
      _ ≤ 8400000*C*(5*t)^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq q 3) (by positivity)
      _ = 1050000000*C*t^3 := by ring
  have same : m*p*(4*t^2*(2*m)) ≤ 60*C*t^3 := by
    calc
      _ = 4*t^2*(2*p*m^2) := by ring
      _ ≤ 4*t^2*(5*t*(3*C)) := mul_le_mul_of_nonneg_left
        (mul_le_mul q b (pow_nonneg hm 2) (by positivity)) (by positivity)
      _ = 60*C*t^3 := by ring
  rw [mul_add, mul_add C, mul_add (m*p)]
  refine (add_le_add (add_le_add thin localTerm) same).trans ?_
  calc
    _ = 3550000060*(C*t^3) := by ring
    _ ≤ 2^32*(C*t^3) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 2^32*C*t^3 := by ring

end LatinStrict
