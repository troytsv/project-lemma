module

public import Lemma039.LatinDiscGeometry

@[expose] public section

open Finset
noncomputable section
namespace LatinDisc
variable {p : ℕ} [Fact p.Prime]

def sg (v : ℝ) : ℝ := above 0 v - above 0 (-v)

theorem sg_bound (v : ℝ) : |sg v| ≤ 1 := by
  unfold sg above
  split <;> split <;> norm_num

theorem sg_pos {v : ℝ} (h : 0 < v) : sg v = 1 := by
  simp only [sg, above, ite_eq_left h, ite_eq_right (by linarith : ¬0 < -v), sub_zero]

theorem sg_neg {v : ℝ} (h : v < 0) : sg v = -1 := by
  simp only [sg, above, ite_eq_left (by linarith : 0 < -v), ite_eq_right (not_lt.mpr h.le),
    zero_sub]

theorem sg_zero : sg 0 = 0 := by simp [sg]

theorem sg_cost (hp : 5 ≤ p) (x y : ℝ) :
    rMass (p := p) (fun s t => sg (gap x y s t)) ≤ slopeCost p := by
  have h := (rm_sub _ _).trans (add_le_add
    (gap_high hp x y (le_refl 0)) (gap_low hp x y (le_refl 0)))
  exact h.trans (by rw [slopeCost, two_mul]; exact le_add_of_nonneg_left zero_le_one)

def slope (w v : ℝ) : ℝ :=
  if w ≤ 0 then 2*above (-w) v - 1 else 1 - 2*above w (-v)

theorem slope_cost (hp : 5 ≤ p) (x y w : ℝ) :
    rMass (p := p) (fun s t => slope w (gap x y s t)) ≤ slopeCost p := by
  by_cases hw : w ≤ 0
  · simp only [slope, ite_eq_left hw]
    have h := gap_high hp x y (neg_nonneg.mpr hw)
    refine (rm_sub (fun s t => 2*above (-w) (gap x y s t))
      (fun _ _ : ZMod p => 1)).trans ?_
    rw [rm_scale 2 (fun s t => above (-w) (gap x y s t)), rm_one, slopeCost,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h]
  · simp only [slope, ite_eq_right hw]
    have h := gap_low hp x y (lt_of_not_ge hw).le
    refine (rm_sub (fun _ _ : ZMod p => 1) (fun s t => 2*above w (-gap x y s t))).trans ?_
    rw [rm_scale 2 (fun s t => above w (-gap x y s t)), rm_one, slopeCost,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h]

theorem affine_step {a b v : ℝ} (hab : a ≤ b) (h : ¬ (a < -v ∧ -v < b)) :
    |v+b| - |v+a| = (b-a) * slope ((a+b)/2) v := by
  rcases hab.eq_or_lt with rfl|hlt
  · simp
  rcases lt_or_ge a (-v) with hm|hm
  · have h1 : v+b ≤ 0 := by linarith only [not_lt.mp (fun hh => h ⟨hm,hh⟩)]
    rw [abs_of_nonpos h1, abs_of_nonpos (show v+a ≤ 0 by linarith)]
    have e : slope ((a+b)/2) v = -1 := by
      unfold slope above
      split <;> split <;> norm_num <;> linarith
    rw [e]
    ring
  · rw [abs_of_nonneg (show 0 ≤ v+b by linarith), abs_of_nonneg (show 0 ≤ v+a by linarith)]
    have e : slope ((a+b)/2) v = 1 := by
      unfold slope above
      split <;> split <;> norm_num <;> linarith
    rw [e]
    ring

def inc (x y a b : ℝ) (s t : ZMod p) := |gap x y s t+b| - |gap x y s t+a|

theorem chains (hp : 5 ≤ p) (x y : ℝ) (S : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    (hS : ∀ s t : ZMod p, a < -gap x y s t → -gap x y s t < b → -gap x y s t ∈ S) :
    rMass (p := p) (inc x y a b) ≤ (b-a) * slopeCost p := by
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    have eq : inc (p := p) x y a b = fun s t =>
        (b-a) * slope ((a+b)/2) (gap x y s t) := by
      funext s t
      exact affine_step hab (fun h => notMem_empty _ (hS s t h.1 h.2))
    rw [eq, rm_scale (b-a) (fun s t => slope ((a+b)/2) (gap x y s t)),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact mul_le_mul_of_nonneg_left (slope_cost hp _ _ _) (sub_nonneg.mpr hab)
  | @insert c S _ ih =>
    by_cases h : a < c ∧ c < b
    · have h1 := ih h.1.le (by
        intro s t e f
        exact (mem_insert.mp (hS s t e (f.trans h.2))).resolve_left f.ne)
      have h2 := ih h.2.le (by
        intro s t e f
        exact (mem_insert.mp (hS s t (h.1.trans e) f)).resolve_left e.ne')
      have eq : inc (p := p) x y a b = fun s t => inc x y a c s t + inc x y c b s t := by
        funext s t
        unfold inc
        ring
      rw [eq]
      exact ((rm_add _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    · apply ih hab
      intro s t e f
      exact (mem_insert.mp (hS s t e f)).resolve_left (fun hd => h (hd ▸ And.intro e f))

theorem inc_cost (hp : 5 ≤ p) (x y a b : ℝ) :
    rMass (p := p) (inc x y a b) ≤ |b-a| * slopeCost p := by
  have f (u v : ℝ) (h : u ≤ v) : rMass (p := p) (inc x y u v) ≤ (v-u) * slopeCost p := by
    apply chains hp x y (univ.image (fun z : ZMod p × ZMod p => -gap x y z.1 z.2)) h
    intro s t _ _
    exact mem_image.mpr ⟨(s,t), mem_univ _, rfl⟩
  rcases le_total a b with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact f _ _ h
  · have e : inc (p := p) x y a b = fun s t => -1 * inc x y b a s t := by
      funext s t
      unfold inc
      ring
    rw [e, rm_scale (-1) (inc x y b a), abs_neg, abs_one, one_mul, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact f _ _ h

end LatinDisc
