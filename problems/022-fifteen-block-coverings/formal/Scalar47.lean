import Core47
import Single47
import Triple47
import Multiple47
import More47

open Finset
namespace Stars15.Wide

structure Scalar47 (δ w f : ℝ) (n : ℕ) : Prop where
  floor : 39/8 ≤ w
  once : n ≤ 1 → 59/10 ≤ w
  clean : n = 0 → 79/12 ≤ w
  nn : 0 ≤ f
  top : f ≤ (n:ℝ)*(5-(w+δ)/3)

namespace Scalar47
variable {δ w f : ℝ} {n : ℕ}
theorem zero (h : Scalar47 δ w f n) (a : n = 0) : f = 0 := by
  have u := h.top
  norm_num [a] at u
  linarith [h.nn]

end Scalar47

def Hits47 (a b c d e : ℝ) : Prop :=
  a+b+c = 93/4 ∨ a+b+d = 93/4 ∨ a+b+e = 93/4 ∨ a+c+d = 93/4 ∨
  a+c+e = 93/4 ∨ a+d+e = 93/4 ∨ b+c+d = 93/4 ∨ b+c+e = 93/4 ∨
  b+d+e = 93/4 ∨ c+d+e = 93/4

end Stars15.Wide
