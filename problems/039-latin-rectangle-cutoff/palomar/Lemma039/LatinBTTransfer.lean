module

public import Lemma039.LatinBTNine
public import Lemma039.LatinBTMass

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

variable {E : Type*} [Fintype E] {m p : ℕ} [NeZero m] [Fact p.Prime]
  {z : E → H m} {T : Finset (ZMod p)}

/-- A sum over the actual symbols, ordered and sampled with replacement. -/
def basicSq (z : E → H m) (T : Finset (ZMod p)) :=
  ∑ w ∈ symbols E T, ∑ u ∈ symbols E T, ∑ v ∈ symbols E T,
    (basic T (label z u) (label z v) (label z w) - 1/3)^2

omit [NeZero m] in
private theorem move_pos (W U : G m p) : move false W U = W+U := rfl

omit [NeZero m] in
private theorem move_neg (W U : G m p) : move true W U = W-U := by
  rw [sub_eq_add_neg]
  rfl

theorem transfer (hp : m < p) (h5 : 5 ≤ p) (hT : Transversal T) (hz : thin z) :
    basicSq z T ≤ 3*((symbols E T).card:ℝ)^3 / (p:ℝ)^2 +
      240 * (symbols E T).card * totalSq m p := by
  have line (w) (hw : w ∈ symbols E T) (u) (_ : u ∈ symbols E T)
      (v) (_ : v ∈ symbols E T) :=
    basic_square hp h5 hT (label z u) (label z v) (label z w) (hT.ne_zero (mem_product.mp hw).2)
  refine (sum_le_sum (fun w hw => sum_le_sum (fun u hu =>
    sum_le_sum (line w hw u hu)))).trans ?_
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
  have a := face_mass hz T false false
  have b := face_mass hz T false true
  have c := face_mass hz T true false
  have d := face_mass hz T true true
  have g (v : Bool) := mul_le_mul_of_nonneg_left (spoke_mass (by omega : 2<p) hz T v)
    (Nat.cast_nonneg (symbols E T).card : (0:ℝ) ≤ _)
  have e := g false
  have f := g true
  simp only [move_pos,move_neg] at a b c d e f
  simp only [div_eq_mul_inv]
  linarith only [a,b,c,d,e,f]

theorem transfer_closed (hp : m < p) (h5 : 5 ≤ p) (hT : Transversal T) (hz : thin z) :
    basicSq z T ≤ 3*((symbols E T).card:ℝ)^3 / (p:ℝ)^2 +
      240 * (symbols E T).card *
        ((2 * 227^2 * (m:ℝ)) / ((B m:ℝ) * width p) * ((m:ℝ)^2*p)^2) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have hpp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (transfer hp h5 hT hz).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp (gram_bound m p hp))
    (by positivity)

end LatinBetween
end
