module

public import Lemma039.LatinGrowthStage

@[expose] public section

open LatinPhase
noncomputable section
namespace LatinGrowth

theorem charge_le_one {m C : ℕ} (hc : B m < C) :
    0 ≤ charge m C ∧ charge m C ≤ 1 := by
  have cp : 0 < (C:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hc
  have b : (B m:ℝ) ≤ C := by exact_mod_cast hc.le
  have c : ((C-m^2:ℕ):ℝ) ≤ C := by exact_mod_cast Nat.sub_le C (m^2)
  unfold charge
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 3*(C:ℝ)^2)]
  have h := mul_le_mul b c (by positivity) cp.le
  linarith only [h, sq_nonneg (C:ℝ)]

/-- The arithmetic use of the ordered-triple budget. No change of sample. -/
theorem third_term {m p s : ℕ} (hm : 2 ≤ m) (ps : s ≤ p) {G H : ℝ}
    (hg : 0 ≤ G) (triple : (m:ℝ)*p*H^2 ≤ G^2*LatinDisc.levels p^2) :
    Real.sqrt s * H ≤ G * loss m p := by
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h := (mul_le_mul_of_nonneg_left (show (s:ℝ) ≤ p by exact_mod_cast ps) mp.le)
  have hb := (mul_le_mul_of_nonneg_right h (sq_nonneg H)).trans triple
  apply le_of_sq_le_sq _ (mul_nonneg hg (loss_pos hm p).le)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, loss, div_pow,
    Real.sq_sqrt mp.le, ← mul_div_assoc, le_div_iff₀ mp]
  linarith only [hb]

theorem inflation {m p n N : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    (h : (N:ℝ) / n ≤ 1+2/(m:ℝ)^2) :
    ((N:ℝ)/n)^2 ≤ 4 ∧ ((N:ℝ)/n)^2 ≤ 1+6*loss m p := by
  have x : (2:ℝ) ≤ m := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := by linarith only [x]
  have m2 := le_mul_of_one_le_left mp.le (show (1:ℝ) ≤ m by linarith only [x])
  have u : 1/(m:ℝ)^2 ≤ loss m p :=
    (div_le_div_of_nonneg_left zero_le_one mp (by rwa [sq])).trans (loss_dominates hm p).1
  have d : 2/(m:ℝ)^2 ≤ 1 :=
    (div_le_one (by positivity : (0:ℝ) < (m:ℝ)^2)).mpr (by rw [sq]; exact x.trans m2)
  have e := pow_le_pow_left₀ (by positivity : 0 ≤ (N:ℝ)/n) h 2
  have f := mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 2/(m:ℝ)^2)
  rw [show 2/(m:ℝ)^2 = 2*(1/(m:ℝ)^2) by ring] at e f d
  constructor <;> linarith only [e,f,d,u]

theorem edge_term {m p n N : ℕ} (hm : 2 ≤ m) (mn : m ≤ n)
    (s : 2*(N-n) ≤ N) :
    Real.sqrt (2*((N-n:ℕ):ℝ)*N)/(n:ℝ)^3 ≤ 2*loss m p := by
  have sn : 2*((N-n:ℕ):ℝ) ≤ N := by exact_mod_cast s
  have nn : (N:ℝ) ≤ 2*n := by exact_mod_cast (show N ≤ 2*n by omega)
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have np := zero_lt_one.trans_le n1
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have mm : (m:ℝ) ≤ (n:ℝ)^2 := by
    rw [sq]
    exact (show (m:ℝ) ≤ n by exact_mod_cast mn).trans (le_mul_of_one_le_right np.le n1)
  have root : Real.sqrt (2*((N-n:ℕ):ℝ)*N) ≤ N := by
    apply le_of_sq_le_sq _ (Nat.cast_nonneg N)
    rw [Real.sq_sqrt (by positivity), sq]
    exact mul_le_mul_of_nonneg_right sn (Nat.cast_nonneg _)
  calc
    _ ≤ 2*n/(n:ℝ)^3 := div_le_div_of_nonneg_right (root.trans nn) (by positivity)
    _ = 2*(1/(n:ℝ)^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_left zero_le_one mp mm).trans (loss_dominates hm p).1) (by norm_num)

theorem size_terms {a : ℝ} {m p k N n : ℕ} (hm : 2 ≤ m) (hp : 5 ≤ p)
    (w : Sizes a m p k N) (lo : forCeil k a ≤ n) (hi : n ≤ forFloor k a) :
    0 < n ∧ k ≤ n ∧ m ≤ n ∧ N-n ≤ p ∧ n ≤ N := by
  have kn := w.le.trans lo
  have mp : 8*m ≤ m^2*p := by
    have x := Nat.mul_le_mul hm hp
    have y : 8 ≤ m*p := by omega
    simpa only [sq, mul_assoc, Nat.mul_comm 8 m] using Nat.mul_le_mul_left m y
  have mn : m ≤ n := by have := w.high; omega
  have t : half p ≤ p := by unfold half; omega
  exact ⟨w.k_pos.trans_le kn,kn,mn,by have := w.drop; omega,hi.trans w.full_le⟩

end LatinGrowth
end
