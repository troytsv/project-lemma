module

public import Lemma039.LatinDiscReal
public import Lemma039.LatinDiscFold
public import Lemma039.LatinDiscFlagTV

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinDisc
variable {p : ℕ} [Fact p.Prime]

def flagCost (p : ℕ) : ℝ := 5*levels p
def stepCost (p : ℕ) : ℝ := 2*(flagCost p)^2
def slopeCost (p : ℕ) : ℝ := 1+2*stepCost p

theorem flagCost_ge (p : ℕ) : 1 ≤ flagCost p := by
  rw [flagCost]
  linarith only [levels_ge p]

theorem stepCost_nn (p : ℕ) : 0 ≤ stepCost p := by unfold stepCost; positivity

theorem slopeCost_nn (p : ℕ) : 0 ≤ slopeCost p := by
  exact add_nonneg one_pos.le (mul_nonneg (by norm_num) (stepCost_nn p))

def phaseAt (x : ℝ) (a b s t : ZMod p) := arg (a*s + b*t) + x

theorem flag_period (u : ℝ) {x y : ℝ} (h : Period x y) : flag u x = flag u y := by
  obtain ⟨i, rfl⟩ := h
  simp only [flag, Int.fract_add_intCast]

theorem flag_cost (u x : ℝ) (a b : ZMod p) :
    rMass (fun s t => flag u (phaseAt x a b s t)) ≤ flagCost p := by
  let z (s : ZMod p) := flag u (arg s + x)
  have hb (s) : |z s| ≤ 1 := by unfold z flag; split <;> norm_num
  have hv : vTotal z ≤ 4 := wrap_tv (u/4) (1/2-u/4) x
  exact (rm_form z hb hv a b).trans_eq (by unfold flagCost; ring)

theorem phase_neg (x : ℝ) (a b s t : ZMod p) :
    Period (-(phaseAt x a b s t)) (phaseAt (-x) (-a) (-b) s t) := by
  rw [phaseAt, phaseAt, neg_add, neg_mul, neg_mul, ← neg_add (a*s) (b*t)]
  exact (arg_neg (a*s+b*t)).add (Period.refl (-x))

theorem step_cost (u x y : ℝ) (hu : 0 ≤ u) (a b c d : ZMod p) :
    rMass (fun s t => if u <
      folded (phaseAt x a b s t + phaseAt y c d s t) -
      folded (phaseAt x a b s t - phaseAt y c d s t)
        then (1:ℝ) else 0) ≤ stepCost p := by
  simp_rw [gap_level hu, flag_period u (phase_neg x a b _ _),
    flag_period u (phase_neg y c d _ _)]
  rw [stepCost, sq, two_mul]
  exact (rm_add _ _).trans (add_le_add
    (rm_mul _ _ (flag_cost u x a b) (flag_cost u y c d))
    (rm_mul _ _ (flag_cost u (-x) (-a) (-b)) (flag_cost u (-y) (-c) (-d))))

def gap (x y : ℝ) (s t : ZMod p) := score x s - score y t

theorem gap_split (hp : 5 ≤ p) (x y : ℝ) (s t : ZMod p) :
    gap x y s t =
    folded (phaseAt ((x+y)/2) (2⁻¹) (2⁻¹) s t + phaseAt ((x-y)/2) (2⁻¹) (-(2⁻¹)) s t) -
    folded (phaseAt ((x+y)/2) (2⁻¹) (2⁻¹) s t - phaseAt ((x-y)/2) (2⁻¹) (-(2⁻¹)) s t) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro he
    apply LatinPhase.one_ne_neg_one hp
    rw [eq_neg_iff_add_eq_zero, one_add_one_eq_two]
    exact he
  let a := (2:ZMod p)⁻¹
  let b := a*s+a*t
  let c := a*s+(-a)*t
  have hv : a+a = 1 := by rw [← two_mul, show a = (2:ZMod p)⁻¹ from rfl, mul_inv_cancel₀ h2]
  have hs : b+c=s := by
    calc
      _ = (a+a)*s := by dsimp [b,c]; ring
      _ = _ := by rw [hv, one_mul]
  have ht : b-c=t := by
    calc
      _ = (a+a)*t := by dsimp [b,c]; ring
      _ = _ := by rw [hv, one_mul]
  have e := ((arg_add b c).add (Period.refl x)).folded_eq
  have f := ((arg_sub b c).add (Period.refl y)).folded_eq
  rw [hs] at e
  rw [ht] at f
  rw [gap, score, score, ← e, ← f]
  change _ = folded (arg b + (x+y)/2 + (arg c + (x-y)/2)) -
    folded (arg b + (x+y)/2 - (arg c + (x-y)/2))
  congr 2 <;> ring

def above (u v : ℝ) : ℝ := if u < v then 1 else 0

theorem gap_high (hp : 5 ≤ p) (x y : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    rMass (p := p) (fun s t => above u (gap x y s t)) ≤ stepCost p := by
  simp_rw [above, gap_split hp x y]
  exact step_cost _ _ _ hu _ _ _ _

theorem gap_low (hp : 5 ≤ p) (x y : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    rMass (p := p) (fun s t => above u (-gap x y s t)) ≤ stepCost p := by
  have flip (s t : ZMod p) : -gap x y s t = gap y x t s := by simp only [gap, neg_sub]
  have sw (z : ℝ) (a b s t : ZMod p) : phaseAt z a b t s = phaseAt z b a s t := by
    rw [phaseAt, phaseAt, add_comm (a*t)]
  have h (s t : ZMod p) : -gap x y s t =
      folded (phaseAt ((y+x)/2) (2⁻¹) (2⁻¹) s t + phaseAt ((y-x)/2) (-(2⁻¹)) (2⁻¹) s t) -
      folded (phaseAt ((y+x)/2) (2⁻¹) (2⁻¹) s t - phaseAt ((y-x)/2) (-(2⁻¹)) (2⁻¹) s t) := by
    rw [flip, gap_split hp y x, sw _ _ _ s t, sw _ _ _ s t]
  simp_rw [above, h]
  exact step_cost _ _ _ hu _ _ _ _

end LatinDisc
