module

public import Lemma039.LatinTentBasis
public import Lemma039.LatinMoments

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

variable {E : Type*} [Fintype E] [DecidableEq E] {τ : E → E} {S : Finset ℝ} {J : ℝ}

def waveSum (τ : E → E) (J : ℝ) (a : E) (t : ℝ) :=
  ∑ i, projection τ a i * basis J i t

theorem wave_even (ht : Function.Involutive τ) (J : ℝ) (a : E) :
    waveSum τ J (τ a) = waveSum τ J a := by
  funext t
  apply sum_congr rfl
  intro i _
  rw [projection_symmetric ht,projection_even ht,projection_symmetric ht]

theorem wave_zero (ht : Function.Involutive τ) (J t : ℝ) :
    ∑ a, waveSum τ J a t = 0 := by
  unfold waveSum
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [← sum_mul]
  have col : ∑ a, projection τ a i = 0 := by
    rw [← projection_sum ht i]
    exact sum_congr rfl fun a _ => projection_symmetric ht _ _
  rw [col,zero_mul]

theorem wave_ends (τ : E → E) (j : 0 < J) (size : (Fintype.card E : ℝ) ≤ J^2) (a : E) :
    waveSum τ J a 0 = 0 ∧ waveSum τ J a 1 = 0 := by
  constructor
  · exact sum_eq_zero fun i _ => mul_eq_zero_of_right _ (basis_ends j size i).1
  · exact sum_eq_zero fun i _ => mul_eq_zero_of_right _ (basis_ends j size i).2

theorem wave_lip [Nonempty E] (τ : E → E) (j : 0 < J) (a : E) (u v : ℝ) :
    |waveSum τ J a v - waveSum τ J a u| ≤ ((Fintype.card E:ℝ)*(8*J^3)) * |v-u| := by
  rw [waveSum,waveSum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have b (i : E) :
      |projection τ a i * basis J i v - projection τ a i * basis J i u| ≤ 8*J^3 * |v-u| := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (projection_bound τ a i)).trans (basis_lip j i u v)
  refine (sum_le_sum (fun i _ => b i)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]

theorem wave_first (τ : E → E) (j : 0 < J) (size : (Fintype.card E : ℝ) ≤ J^2)
    (q : Rule S) (hc : basisCuts E J ⊆ S) (a : E) :
    q.val (fun t => (1-2*t) * waveSum τ J a t) = 0 := by
  simp only [waveSum,mul_sum,q.sum]
  apply sum_eq_zero
  intro i _
  simp only [mul_left_comm _ (projection τ a i),q.mul,(basis_moments j size q hc i).1,mul_zero]

theorem wave_unit (τ : E → E) (j : 0 < J) (size : (Fintype.card E : ℝ) ≤ J^2)
    (q : Rule S) (hc : basisCuts E J ⊆ S) (i c : E) :
    q.val (fun t => basis J i t * waveSum τ J c t) = projection τ c i / 3 := by
  simp only [waveSum,mul_sum,q.sum]
  calc
    _ = ∑ k, (delta i k * projection τ c k)/3 := by
      apply sum_congr rfl
      intro k _
      simp only [mul_left_comm _ (projection τ c k),q.mul,basis_gram j size q hc]
      ring
    _ = _ := by rw [← sum_div,delta_sum]

theorem wave_gram (ht : Function.Involutive τ) (j : 0 < J) (size : (Fintype.card E : ℝ) ≤ J^2)
    (q : Rule S) (hc : basisCuts E J ⊆ S) (a c : E) :
    q.val (fun t => waveSum τ J a t * waveSum τ J c t) = projection τ a c / 3 := by
  change q.val (fun t => (∑ i, projection τ a i * basis J i t) * waveSum τ J c t) = _
  simp only [sum_mul,q.sum]
  calc
    _ = ∑ i, (projection τ a i * projection τ c i)/3 := by
      apply sum_congr rfl
      intro i _
      rw [show (fun t => projection τ a i * basis J i t * waveSum τ J c t) =
        (fun t => projection τ a i * (basis J i t * waveSum τ J c t)) by funext t; ring,
        q.mul,wave_unit τ j size q hc]
      ring
    _ = _ := by rw [← sum_div,projection_gram ht]

/-- Any J with J² ≥ R works. The usual choice is ceil(sqrt R). -/
def tents [Nonempty E] (ht : Function.Involutive τ) (j : 0 < J)
    (size : (Fintype.card E : ℝ) ≤ J^2) : Signal τ where
  G := waveSum τ J
  knots := basisCuts E J
  K := Fintype.card E * (8*J^3)
  nonneg := by positivity
  ends := wave_ends τ j size
  lip := wave_lip τ j
  even := wave_even ht J
  zero := wave_zero ht J
  first := fun q hc => wave_first τ j size q hc
  gram := fun q hc => wave_gram ht j size q hc

end LatinCalibration
end
