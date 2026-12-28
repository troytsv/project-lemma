module

public import Lemma039.LatinFold

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

variable {E : Type*} [Fintype E] {m p : ℕ} [Fact p.Prime]
  {F g : E → ℝ → ℝ}

structure Balanced (F g : E → ℝ → ℝ) : Prop where
  quantile : ∀ a, Quantile (F a) (g a)
  center : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (∑ a, F a t) = (Fintype.card E : ℝ) * t

theorem tie_cap (h : Balanced F g) (z : E → H m) (b : H m) (i : E × ZMod p) :
    (tieCount (full E p) (entries z g b) i : ℝ) ≤ 2 * (Fintype.card E : ℝ) := by
  rw [tieCount,natCast_card_filter,full,symbols,sum_product]
  refine (sum_le_sum (s := univ) (fun a _ =>
    key_mass p (h.quantile a) (theta b (z a)) (entries z g b i))).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

theorem credit_eq_hit (s t : ℝ) :
    credit s t = hit s t - (if s = t then (1:ℝ) else 0)/2 := by
  rcases lt_trichotomy s t with h|h|h
  · simp [credit,hit,h,h.le,h.ne]
  · subst s
    norm_num [credit,hit]
  · simp [credit,hit,not_le.mpr h,not_lt.mpr h.le,h.ne']

theorem key_credit (p : ℕ) [Fact p.Prime] {D u : ℝ → ℝ} (q : Quantile D u)
    (x t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    |(∑ s ∈ LatinPhase.star p, credit (u (score x s)) t) - width p * D t| ≤ 5 := by
  have a := abs_le.mp (key_star p q x t ht hu)
  have b := key_mass p q x t
  have c : 0 ≤ ∑ s ∈ LatinPhase.star p, if u (score x s) = t then (1:ℝ) else 0 :=
    sum_nonneg fun _ _ => by split <;> norm_num
  simp only [credit_eq_hit,sum_sub_distrib,← sum_div]
  apply abs_le.mpr
  constructor <;> linarith only [a.1,a.2,b,c]

variable [Nonempty E]

theorem mid_key (h : Balanced F g) (z : E → H m) (b : H m) (a : E) (s : ZMod p) :
    |mid z g b a s - key z g b a s| ≤ 5 / width p := by
  let t := key z g b a s
  have hu : 0 ≤ score (theta b (z a)) s ∧ score (theta b (z a)) s ≤ 1 := folded_bounds _
  have ht := (h.quantile a).inv _ hu.1 hu.2
  have err : |∑ c, ((∑ u ∈ LatinPhase.star p, credit (key z g b c u) t) -
      width p * F c t)| ≤ ∑ _ : E, (5:ℝ) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ =>
      key_credit p (h.quantile c) (theta b (z c)) t ht.1 ht.2.1)
  rw [sum_sub_distrib, ← mul_sum, h.center t ht.1 ht.2.1, sum_const,card_univ,nsmul_eq_mul] at err
  let R : ℝ := Fintype.card E
  have r : 0 < R := card_real_pos E
  have d := wide p
  change |(∑ c, ∑ u ∈ LatinPhase.star p, credit (key z g b c u) t) / (R * width p) - t| ≤ _
  have scal (x : ℝ) : x / (R*width p) - t =
      (x - width p*(R*t)) / (R*width p) := by field_simp
  rw [scal,abs_div,abs_of_pos (mul_pos r d)]
  refine (div_le_div_of_nonneg_right err (mul_pos r d).le).trans ?_
  exact le_of_eq (by field_simp; rfl)

def cdf (p : ℕ) [Fact p.Prime] (z : E → H m) (g : E → ℝ → ℝ) (b : H m) (a : E)
    (t : ℝ) := sMean (p := p) (fun s => hit (mid z g b a s) t)

/-- A single finite error independent of the displacement, whenever the
    distributions have slopes between 1/2 and 2 and pool to the identity. -/
theorem cdf_close (p : ℕ) [Fact p.Prime] (h : Balanced F g)
    (z : E → H m) (b : H m) (a : E) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    |cdf p z g b a t - F a t| ≤ 14 / width p := by
  have d := wide p
  have dn : 0 ≤ 5 / width p := by positivity
  have q := h.quantile a
  have L (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
      |sMean (p := p) (fun s => hit (key z g b a s) x) - F a x| ≤ 4 / width p := by
    have sc (v : ℝ) : v / width p - F a x =
        (v - width p*(F a x)) / width p := by field_simp
    rw [sMean,sc,abs_div,abs_of_pos d]
    exact div_le_div_of_nonneg_right (key_star p q (theta b (z a)) x h0 h1) d.le
  have cmp (f k : ZMod p → ℝ) (c : ∀ s, f s ≤ k s) : sMean f ≤ sMean k :=
    div_le_div_of_nonneg_right (sum_le_sum (fun s _ => c s)) d.le
  have z14 : 14 / width p = 2 * (5 / width p) + 4 / width p := by ring
  have nf : 0 ≤ 4 / width p := by positivity
  rw [abs_le,z14]
  constructor
  · rcases le_total 0 (t-5/width p) with low|small
    · have high := (sub_le_self t dn).trans hu
      have w : sMean (p := p) (fun s => hit (key z g b a s) (t-5/width p)) ≤
          cdf p z g b a t := by
        apply cmp
        intro s
        by_cases e : key z g b a s ≤ t-5/width p
        · have f : mid z g b a s ≤ t := by
            linarith only [e,(abs_le.mp (mid_key h z b a s)).2]
          simp only [hit,ite_eq_left e,ite_eq_left f,le_refl]
        · rw [hit,ite_eq_right e]
          exact (hit_bounds _ _).1
      linarith only [w,(abs_le.mp (L _ low high)).1,
        (q.slopes _ _ low (sub_le_self t dn) hu).2]
    · have w : 0 ≤ cdf p z g b a t :=
        div_nonneg (sum_nonneg fun _ _ => (hit_bounds _ _).1) d.le
      linarith only [w,small,q.left,(q.slopes 0 t le_rfl ht hu).2,nf]
  · rcases le_total (t+5/width p) 1 with high|big
    · have low := add_nonneg ht dn
      have w : cdf p z g b a t ≤
          sMean (p := p) (fun s => hit (key z g b a s) (t+5/width p)) := by
        apply cmp
        intro s
        by_cases e : mid z g b a s ≤ t
        · have f : key z g b a s ≤ t+5/width p := by
            linarith only [e,(abs_le.mp (mid_key h z b a s)).1]
          simp only [hit,ite_eq_left e,ite_eq_left f,le_refl]
        · rw [hit,ite_eq_right e]
          exact (hit_bounds _ _).1
      linarith only [w,(abs_le.mp (L _ low high)).2,
        (q.slopes t _ ht (le_add_of_nonneg_right dn) high).2]
    · have w : cdf p z g b a t ≤ 1 :=
        (cmp _ (fun _ => 1) (fun s => (hit_bounds _ _).2)).trans (sMean_const p 1).le
      linarith only [w,big,q.right,(q.slopes t 1 ht hu le_rfl).2,nf]

end LatinCalibration
end
