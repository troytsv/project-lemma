module

public import Lemma039.Smooth
public import Lemma039.Bill

@[expose] public section

open Finset
namespace LatinGrid
namespace Strip

variable {k n w s : ℕ} (g : Strip n w)

theorem edge_error (p : Fin n) :
    |avg (g.shift p)| ≤ (2*w:ℚ) * edge (3*w) p := by
  have : NeZero (2*w) := ⟨ne_of_gt (Nat.mul_pos (by decide) g.pos)⟩
  by_cases h : inside (3*w) p
  · rw [g.shift_mean p h,edge,ite_eq_left h,abs_zero,mul_zero]
  rw [edge,ite_eq_right h,mul_one]
  exact (ave_abs _).trans (ave_le (g.shift_bound p))

theorem signed_shift (p : Fin k → Fin n) (c : Fin k → ℚ) (hc : ∀ i, |c i| = 1)
    (hs : 0 < s) (hk : k ≤ s^2) :
    avg (fun ω : Fin k → Coin w => |∑ i, c i * g.shift (p i) (ω i)|) ≤
      2*(s:ℚ)*w + ∑ i, (2*w:ℚ) * edge (3*w) (p i) := by
  have hw := g.pos
  have : NeZero (2*w) := ⟨ne_of_gt (Nat.mul_pos (by decide) hw)⟩
  let f (i : Fin k) (u : Coin w) := c i * g.shift (p i) u
  let total (ω : Fin k → Coin w) := ∑ i, f i (ω i)
  let μ := ∑ i, avg (f i)
  have sq : avg (fun ω => (total ω - μ)^2) ≤ (2*(s:ℚ)*w)^2 := by
    simp only [total,μ,← sum_sub_distrib,indep_var]
    calc
      _ ≤ ∑ _i : Fin k, (2*(w:ℚ))^2 := by
        apply sum_le_sum
        intro i _
        apply var_le_sq
        intro u
        rw [show f i u = c i * g.shift (p i) u by rfl,abs_mul,hc,one_mul]
        exact g.shift_bound _ _
      _ ≤ _ := by
        rw [sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul]
        have h : (k:ℚ) ≤ s^2 := by exact_mod_cast hk
        linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (w:ℚ))]
  have he : |μ| ≤ ∑ i, (2*w:ℚ)*edge (3*w) (p i) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    unfold f
    rw [ave_mul,abs_mul,hc,one_mul]
    exact g.edge_error _
  have ht := avg_triangle total μ 0
  simp only [sub_zero] at ht
  exact ht.trans (add_le_add (mean_abs_of_sq _ _ (by positivity) sq) he)

def shifts (P : Layout k n) (ω : Fin k → Coin w) (i : Fin k) (x : Fin n) :=
  g.shift (P i x) (ω i)

theorem summed_shift (P : Layout k n) (hs : 0 < s) (hk : k ≤ s^2) :
    avg (fun ω => bill P (g.shifts P ω)) ≤
      2*(n:ℚ)^2*s*w + 12*k*n*(w:ℚ)^2 := by
  let r (x y : Fin n) (i : Fin k) := if P i x < P i y then (-1:ℚ) else 1
  have hr (x y : Fin n) (i : Fin k) : |r x y i| = 1 := by unfold r; split <;> norm_num
  have h := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ =>
    g.signed_shift (fun i => P i x) (r x y) (hr x y) hs hk
  have he : (∑ x, ∑ i, (2*w:ℚ) * edge (3*w) (P i x)) ≤ 12*k*(w:ℚ)^2 := by
    rw [sum_comm]
    have hb (i : Fin k) : (∑ x, (2*w:ℚ) * edge (3*w) (P i x)) ≤
        (2*w:ℚ) * (2*↑(3*w:ℕ)) := by
      rw [← mul_sum, Equiv.sum_comp (P i) (edge (3*w))]
      exact mul_le_mul_of_nonneg_left (edge_count _ _) (by positivity)
    apply (sum_le_sum (s:=univ) (fun i _ => hb i)).trans_eq
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  simp only [bill,shifts,ave_sum]
  refine h.trans ?_
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℚ) n)]

end Strip
end LatinGrid
