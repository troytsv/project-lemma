module

public import Lemma039.LatinPool
public import Lemma039.LatinSaw
public import Lemma039.LatinScore
public import Lemma039.LatinInverse

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

def hit (x t : ℝ) : ℝ := if x ≤ t then 1 else 0

theorem hit_bounds (x t : ℝ) : 0 ≤ hit x t ∧ hit x t ≤ 1 := by
  unfold hit
  split <;> norm_num

variable {p : ℕ} [Fact p.Prime]

theorem half_mod (p : ℕ) [Fact p.Prime] (x t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    |(∑ s : ZMod p, if Int.fract (arg s + x) < t then (1:ℝ) else 0) -
      (p:ℝ) * t| ≤ 1 := by
  have h : (∑ s : ZMod p, if Int.fract (arg s + x) < t then (1:ℝ) else 0) =
      ∑ j ∈ range p, if Int.fract (x + (j:ℝ)/p) < t then (1:ℝ) else 0 := by
    apply sum_bij' (fun (s : ZMod p) _ => s.val) (fun (j : ℕ) _ => (j : ZMod p))
    · exact fun s _ => mem_range.mpr (ZMod.val_lt s)
    · exact fun _ _ => mem_univ _
    · exact fun s _ => ZMod.natCast_zmod_val s
    · exact fun j hj => (ZMod.val_natCast p j).trans (Nat.mod_eq_of_lt (mem_range.mp hj))
    · exact fun s _ => by rw [arg,add_comm _ x]
  rw [h]
  exact half_open (NeZero.pos p) x t ht hu

/-- The lower branch includes its right endpoint, so there is one explicit atom here. -/
theorem fold_split (y t : ℝ) (hu : t < 1) : hit (folded y) t =
    (if Int.fract y < t/2 then (1:ℝ) else 0) +
    (1 - (if Int.fract y < 1 - t/2 then 1 else 0)) +
    (if Int.fract y = t/2 then 1 else 0) := by
  rw [hit,folded]
  have e : 2 * min (Int.fract y) (1 - Int.fract y) ≤ t ↔
      Int.fract y ≤ t/2 ∨ 1 - t/2 ≤ Int.fract y := by
    rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ)<2), min_le_iff]
    apply or_congr_right
    constructor <;> intro h <;> linarith
  simp only [e]
  rcases lt_trichotomy (Int.fract y) (t/2) with h|h|h
  · simp [h, h.le, h.ne, (show Int.fract y < 1-t/2 by linarith)]
  · simp [h, (show t/2 < 1-t/2 by linarith)]
  · rcases lt_or_ge (Int.fract y) (1-t/2) with d|d
    · simp [not_le.mpr h, h.ne', not_lt.mpr h.le, d, not_le.mpr d]
    · simp [not_le.mpr h, h.ne', not_lt.mpr h.le, d, not_lt.mpr d]

theorem fold_full (p : ℕ) [Fact p.Prime] (x t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    |(∑ s : ZMod p, hit (score x s) t) - (p:ℝ)*t| ≤ 3 := by
  rcases hu.eq_or_lt with rfl|hl
  · have h (s : ZMod p) : hit (score x s) 1 = 1 := ite_eq_left (folded_bounds _).2
    simp [h,ZMod.card]
  have a := abs_le.mp (half_mod p x (t/2) (by linarith) (by linarith))
  have b := abs_le.mp (half_mod p x (1-t/2) (by linarith) (by linarith))
  have c := fract_mass (p := p) x (t/2)
  have l : 0 ≤ ∑ s : ZMod p, if Int.fract (arg s + x) = t/2 then (1:ℝ) else 0 :=
    sum_nonneg fun _ _ => by split <;> norm_num
  simp only [score,fold_split _ _ hl,sum_add_distrib,sum_sub_distrib,sum_const,
    card_univ,ZMod.card,nsmul_eq_mul]
  apply abs_le.mpr
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c,l]

theorem fold_star (p : ℕ) [Fact p.Prime] (x t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    |(∑ s ∈ LatinPhase.star p, hit (score x s) t) - width p*t| ≤ 4 := by
  have h := abs_le.mp (fold_full p x t ht hu)
  have k := hit_bounds (score x (0 : ZMod p)) t
  rw [sum_star,width,abs_le]
  constructor <;> linarith only [h.1,h.2,k.1,k.2,ht,hu]

theorem Quantile.unit {F g : ℝ → ℝ} (q : Quantile F g) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    0 ≤ F t ∧ F t ≤ 1 := by
  constructor <;> linarith only [q.left,q.right,t0,t1,(q.slopes 0 t le_rfl t0 t1).1,
    (q.slopes t 1 t0 t1 le_rfl).1]

theorem key_star (p : ℕ) [Fact p.Prime] {F g : ℝ → ℝ} (q : Quantile F g) (x t : ℝ)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    |(∑ s ∈ LatinPhase.star p, hit (g (score x s)) t) - width p * F t| ≤ 4 := by
  have e (s : ZMod p) : hit (g (score x s)) t = hit (score x s) (F t) := by
    have a : 0 ≤ score x s ∧ score x s ≤ 1 := folded_bounds _
    simp only [hit, q.le_iff a.1 a.2 ht hu]
  simp only [e]
  exact fold_star p x (F t) (q.unit ht hu).1 (q.unit ht hu).2

theorem key_mass (p : ℕ) [Fact p.Prime] {F g : ℝ → ℝ} (q : Quantile F g) (x t : ℝ) :
    (∑ s ∈ LatinPhase.star p, if g (score x s) = t then (1:ℝ) else 0) ≤ 2 := by
  refine le_trans ?_ (score_mass (p := p) x (F t))
  apply sum_le_sum
  intro s _
  split
  · rename_i h
    have a : 0 ≤ score x s ∧ score x s ≤ 1 := folded_bounds _
    rw [← h,(q.inv _ a.1 a.2).2.2,ite_eq_left rfl]
  · split <;> norm_num

end LatinCalibration
end
