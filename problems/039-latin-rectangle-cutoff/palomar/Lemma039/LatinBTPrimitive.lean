module

public import Lemma039.Grid

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

private theorem gap (x : ℝ) (hx : 2 ≤ x) :
    1/x^2 ≤ 1/(x-1/2) - 1/(x+1/2) := by
  have h1 : 0 < x := by linarith
  have h2 : 0 < x-1/2 := by linarith
  have h3 : 0 < x+1/2 := by linarith
  rw [div_sub_div _ _ h2.ne' h3.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem tail_sq (n : ℕ) : (∑ i ∈ range n, 1/((i:ℝ)+2)^2) ≤ 2/3 := by
  let f (i : ℕ) : ℝ := -(1/(i+3/2))
  calc
    _ ≤ ∑ i ∈ range n, (f (i+1)-f i) := by
      refine sum_le_sum fun i _ => ?_
      refine (gap (i+2) (le_add_of_nonneg_left (by positivity))).trans_eq ?_
      unfold f
      rw [Nat.cast_add, Nat.cast_one]
      ring
    _ = f n - f 0 := sum_range_sub _ _
    _ ≤ _ := by
      have hn : f n ≤ 0 := neg_nonpos.mpr (by positivity)
      have hz : f 0 = -(2/3) := by norm_num [f]
      linarith

theorem tail_divisors (m : ℕ) (hm : 0 < m) :
    (∑ d ∈ m.divisors.erase 1, 1/(d:ℝ)^2) ≤ 2/3 := by
  let s := m.divisors.erase 1
  have bounds (d : ℕ) (hd : d ∈ s) : 2 ≤ d ∧ d ≤ m := by
    obtain ⟨hn,hm'⟩ := mem_erase.mp hd
    have hp := Nat.pos_of_mem_divisors hm'
    exact ⟨by omega, Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hm')⟩
  let j (d : ℕ) := d-2
  have sub : s.image j ⊆ range m := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    have := bounds d hd
    rw [mem_range]
    unfold j
    omega
  have inj : Set.InjOn j s := by
    intro d hd e he hh
    have := bounds d hd
    have := bounds e he
    unfold j at hh
    omega
  calc
    _ = ∑ i ∈ s.image j, 1/((i:ℝ)+2)^2 := by
      rw [sum_image inj]
      exact sum_congr rfl fun d hd => by
        rw [show (j d:ℝ) + 2 = d by exact_mod_cast Nat.sub_add_cancel (bounds d hd).1]
    _ ≤ ∑ i ∈ range m, 1/((i:ℝ)+2)^2 :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
    _ ≤ _ := tail_sq m

theorem b_le (m : ℕ) : (B m:ℝ) ≤ (m:ℝ)^2 := by
  have h : B m ≤ (box m).card := card_filter_le _ _
  rw [box, card_product,card_range,← sq] at h
  exact_mod_cast h

/-- A uniform lower bound including the full set of repeated prime factors. -/
theorem b_density (m : ℕ) (hm : 0 < m) : (m:ℝ)^2 ≤ 3*(B m:ℝ) := by
  have mass := LatinPhase.sum_card hm
  rw [← Nat.sum_div_divisors m (fun d => (B d:ℝ)),
    ← sum_erase_add _ _ (show 1 ∈ m.divisors from Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩),
    Nat.div_one] at mass
  have h : (∑ d ∈ m.divisors.erase 1, (B (m/d):ℝ)) ≤ (m:ℝ)^2*(2/3) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail_divisors m hm) (sq_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun d hd => (b_le _).trans_eq ?_
    have dv := Nat.dvd_of_mem_divisors (mem_erase.mp hd).2
    rw [Nat.cast_div dv (by exact_mod_cast (Nat.pos_of_mem_divisors (mem_erase.mp hd).2).ne')]
    ring
  linarith only [h,mass]

end LatinBetween
end
