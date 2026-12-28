module

public import Lemma039.LatinGrowthTail

@[expose] public section

open LatinPhase
noncomputable section
namespace LatinGrowth

/-- The right hand side of (7), plus the numeric cost of repair. There is
    no quantification over a deleted set or a constructed board here. -/
def estimate (p q k N n : ℕ) (r H : ℝ) :=
  ((N:ℝ)/n)^2 * (r + 3*((k:ℝ)/n)*Real.sqrt (N-n:ℕ)*H) +
  Real.sqrt (2*((N-n:ℕ):ℝ)*N)/(n:ℝ)^3 +
  (LatinRepair.cost k n (varianceScale n) (LatinGrid.width q (step p)):ℝ)/(n:ℝ)^3

def constant (q : ℕ) (G : ℝ) := (2:ℝ)^99+12*G+2^29*(q:ℝ)^2

theorem estimate_pos {p q k N n : ℕ} {r H : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ H) :
    0 ≤ estimate p q k N n r H := by
  unfold estimate LatinRepair.cost
  positivity

private theorem components {y d z r t e c G : ℝ} {q : ℕ}
    (dy : y ≤ 4) (iy : y ≤ 1+6*d) (yy : 0 ≤ y) (dd : 0 ≤ d)
    (z0 : 0 ≤ z) (z1 : z ≤ 1) (gg : 0 ≤ G)
    (rr : r ≤ z + 2^96*d) (tt : t ≤ 3*G*d) (ee : e ≤ 2*d)
    (cc : c ≤ 172*vCoeff q*d) :
    y*(r+t) + e + c ≤ z + constant q G*d := by
  have z2 := mul_le_mul_of_nonneg_left z1 dd
  have v := mul_le_mul_of_nonneg_right iy z0
  have u := mul_le_mul_of_nonneg_right dy
    (show (0:ℝ) ≤ 2^96*d + 3*G*d by positivity)
  have a := mul_le_mul_of_nonneg_left (add_le_add rr tt) yy
  have b := mul_nonneg (sq_nonneg (q:ℝ)) dd
  unfold constant
  unfold vCoeff at cc
  linarith only [a,u,v,z2,b,ee,cc,dd]

theorem all_terms {a G r H : ℝ} {m p k N n C q : ℕ}
    {E : Type} [Fintype E]
    (hm : 2 ≤ m) (hp : 5 ≤ p) (hc : B m < C) (w : Sizes a m p k N)
    (lo : forCeil k a ≤ n) (hi : n ≤ forFloor k a)
    (u : ColumnInput m p k N n q E) (hg : 0 ≤ G) (hr : r ≤ rawUpper m p C)
    (hh : 0 ≤ H) (triple : (m:ℝ)*p*H^2 ≤ G^2*LatinDisc.levels p^2) :
    estimate p q k N n r H ≤ charge m C + constant q G*loss m p := by
  obtain ⟨hn,kn,mn,ps,_⟩ := size_terms hm hp w lo hi
  obtain ⟨sh,_,wi⟩ := w.control n lo hi
  obtain ⟨a1,a2⟩ := inflation (p:=p) hm hn wi
  obtain ⟨z0,z1⟩ := charge_le_one hc
  refine components a1 a2 (sq_nonneg _) (loss_pos hm p).le z0 z1 hg hr ?_
    (edge_term hm mn sh) u.cost
  have kn' := (div_le_one (by positivity : (0:ℝ) < n)).mpr (show (k:ℝ) ≤ n by exact_mod_cast kn)
  have d := third_term hm ps hg triple
  rw [mul_assoc (3*((k:ℝ)/n)), mul_assoc (3:ℝ) G]
  exact mul_le_mul (by simpa using mul_le_mul_of_nonneg_left kn' (by norm_num : (0:ℝ) ≤ 3)) d
    (mul_nonneg (Real.sqrt_nonneg _) hh) (by norm_num)

end LatinGrowth
end
