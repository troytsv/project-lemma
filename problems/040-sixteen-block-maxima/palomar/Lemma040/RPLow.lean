module

public import Lemma040.RPFubini
public import Lemma040.RPPrefix
public import Lemma040.HSMass

@[expose] public section

namespace Heavy16.Price
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {A F : Family} {w v : Weight} {x : ℝ} {p : Rates} {d ell : Nat}

theorem physical (h : Scaled A w v) : Physical A v :=
  ⟨h.sub,h.nonneg,h.cap,h.total⟩

theorem split_charge (h : Scaled A w v) (p : Rates) :
    charge (fours A v) v p + charge (larger A v) v p = charge A v p := by
  obtain ⟨dis,eq⟩ := partition h
  unfold charge
  rw [← sum_union dis,eq]
  refine sum_subset (filter_subset _ _) ?_
  intro S ha hn
  have z := le_antisymm (le_of_not_gt fun t => hn (mem_filter.mpr ⟨ha,t⟩)) (h.nonneg S ha)
  rw [z,zero_mul]

/-- The exact outside sum is a hypothesis. No rank statistic occurs here. -/
theorem low_charge (h : Scaled A w v) (k : Top A v F x)
    (listed : ∀ S ∈ F, d ≤ cost p S)
    (paid : ∀ S ∈ larger A v, d ≤ cost p S + ell)
    (credit : 6*d + (∑ S ∈ fours A v \ F, (d - cost p S)) ≤ ∑ S ∈ F, cost p S) :
    123 * (d : ℝ) ≤ charge A v p + H A v * (ell : ℝ) := by
  obtain ⟨T,hT,e⟩ := k.attained
  have hx : 0 ≤ x := e ▸ (mem_four (k.selected hT)).2.1.le
  have four := pay_prefix (v := v) (p := p) (d := d) (fun S => d - cost p S)
    k.selected (fun S hs => (mem_four hs).2.1.le) hx k.inside
    (fun S hs => k.outside S (mem_sdiff.mp hs).1 (mem_sdiff.mp hs).2)
    listed (fun _ _ _ => by omega) (by rw [k.six]; exact credit)
  have large := pay_part (B := larger A v) (v := v) (p := p) (d := d) (ell := ell)
    (fun S hs => (mem_large hs).2.1.le) (fun S hs _ => paid S hs)
  rw [← split_mass h,add_mul,← split_charge h p,add_assoc]
  exact add_le_add four large

/-- Closed comparisons here are deliberate. A strict quote contradicts them. -/
theorem low_bound (h : Scaled A w v) (k : Top A v F x)
    (listed : ∀ S ∈ F, d ≤ cost p S)
    (paid : ∀ S ∈ larger A v, d ≤ cost p S + ell)
    (credit : 6*d + (∑ S ∈ fours A v \ F, (d - cost p S)) ≤ ∑ S ∈ F, cost p S) :
    615*d ≤ 180*spend p + 420*ell := by
  have c := low_charge h k listed paid credit
  have q := upper (physical h) p
  have b := bounds h
  have m : H A v ≤ 84 := by linarith only [b.incidence,b.total,b.cost]
  have a := mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (α := ℝ) ell)
  have out : 615*(d:ℝ) ≤ 180*(spend p:ℝ) + 420*(ell:ℝ) := by
    linarith only [c,q,a]
  exact_mod_cast out

theorem low (h : Scaled A w v) (k : Top A v F x) (q : Low A F v p d ell) : False :=
  (not_lt_of_ge (low_bound h k q.listed q.paid q.credit)) q.strict

end Heavy16.Price
