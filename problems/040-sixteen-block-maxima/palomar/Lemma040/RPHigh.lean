module

public import Lemma040.RPFubini
public import Lemma040.RPPrefix
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace Heavy16.Price
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {A J F : Family} {v : Weight} {p : Rates} {b g : Nat}

/-- The same prefix comparison works on J, including zero-weight rows.
Only positive rows require a base guarantee outside the head. -/
theorem high_charge (h : Physical A v) (j : Eleven A J v) (k : Head J F v)
    (base : ∀ S ∈ live A v, b ≤ cost p S)
    (gain : ∀ S ∈ F, b + g ≤ cost p S)
    (credit : F.card*b + 11*g ≤ ∑ S ∈ F, cost p S) :
    123 * (b:ℝ) + (∑ S ∈ J, v S) * (g:ℝ) ≤ charge A v p := by
  obtain ⟨T,ht,minT⟩ := exists_min_image F v k.nonempty
  have pos := h.nonneg T (j.sub (k.sub ht))
  have onJ : (∑ S ∈ J, v S) * ((b+g : Nat):ℝ) ≤ charge J v p := by
    refine pay_prefix (fun _ => g) k.sub (fun S hs => h.nonneg S (j.sub hs))
      pos minT (fun S hs => k.order T ht S hs) gain ?_ ?_
    · intro S hs hv
      exact Nat.add_le_add_right (base S (mem_filter.mpr ⟨j.sub (mem_sdiff.mp hs).1,hv⟩)) g
    · rw [sum_const,smul_eq_mul,card_sdiff_of_subset k.sub,Nat.mul_add,add_assoc,
        ← Nat.add_mul,Nat.add_sub_of_le (card_le_card k.sub),j.count]
      exact credit
  have rest : (∑ S ∈ A \ J, v S) * (b:ℝ) ≤ charge (A \ J) v p := by
    have r := pay_part (B := A \ J) (v := v) (p := p) (d := b) (ell := 0)
      (fun S hs => h.nonneg S (mem_sdiff.mp hs).1)
      (fun S hs hv => base S (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,hv⟩))
    simpa only [Nat.cast_zero,mul_zero,add_zero] using r
  have parts : charge (A \ J) v p + charge J v p = charge A v p := by
    unfold charge
    exact sum_sdiff j.sub
  rw [Nat.cast_add, mul_add] at onJ
  rw [← h.total,← sum_sdiff j.sub,add_mul,add_assoc,← parts]
  exact add_le_add rest onJ

theorem high_bound (h : Physical A v) (j : Eleven A J v) (k : Head J F v)
    (base : ∀ S ∈ live A v, b ≤ cost p S)
    (gain : ∀ S ∈ F, b + g ≤ cost p S)
    (credit : F.card*b + 11*g ≤ ∑ S ∈ F, cost p S) :
    4920*b + 1968*g ≤ 1440*spend p := by
  have pay := high_charge h j k base gain credit
  have cap := upper h p
  have mass := mul_le_mul_of_nonneg_right j.mass (Nat.cast_nonneg (α := ℝ) g)
  rw [mul_assoc] at mass
  have out : 4920*(b:ℝ) + 1968*(g:ℝ) ≤ 1440*(spend p:ℝ) := by
    linarith only [mass,pay,cap]
  exact_mod_cast out

theorem high (h : Physical A v) (j : Eleven A J v) (k : Head J F v)
    (q : High A F v p b g) : False :=
  (not_lt_of_ge (high_bound h j k q.base q.gain q.credit)) q.strict

end Heavy16.Price
