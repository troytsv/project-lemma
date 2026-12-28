module

public import Lemma039.LatinRationalClasses

@[expose] public section

open LatinPhase LatinRectangle
noncomputable section
namespace LatinRay

/-- The same height works under both natural roundings at these widths. -/
theorem arithmetic {k n u v : ℕ} (hn : 0 < n) (hv : 0 < v) (he : k*v = n*u) :
    (k:ℝ)/n = (u:ℝ)/v ∧ ⌊(u:ℝ)/v*n⌋₊ = k ∧ ⌈(u:ℝ)/v*n⌉₊ = k := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hr : (k:ℝ)/n = (u:ℝ)/v := by
    rw [div_eq_div_iff hn' (by positivity),mul_comm (u:ℝ)]
    exact_mod_cast he
  refine ⟨hr,?_⟩
  rw [← hr,div_mul_cancel₀ _ hn',Nat.floor_natCast,Nat.ceil_natCast]
  exact ⟨rfl,rfl⟩

/-- Fixed class counts, with no rate in p. Allow C = m². -/
theorem widths (ordered : SubsetInput) {m C u v : ℕ}
    (hm : 2 ≤ m) (hb : B m < C) (hc : C ≤ m^2) (hv : 0 < v)
    (hfrac : B m * v = C * u) (ε : ℝ) (he : 0 < ε) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
      let k := B m * ((p-1)/2)
      let n := C * ((p-1)/2)
      5 ≤ p ∧ 2 ≤ k ∧ k < n ∧ (p-1)/2 ≤ k ∧ k*v = n*u ∧
      (k:ℝ)/n = (u:ℝ)/v ∧ ⌊(u:ℝ)/v*n⌋₊ = k ∧ ⌈(u:ℝ)/v*n⌉₊ = k ∧
      ∃ L : Rectangle k n, LatinSelect.score L < ε := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨_,_,_,scores⟩ := class_score ordered hm hb hc
  obtain ⟨P,hP⟩ := scores ε he
  refine ⟨P,fun p hp hpr => ?_⟩
  obtain ⟨h5,hR⟩ := hP p hp hpr
  obtain ⟨hk,hn,ht,_⟩ := LatinSelect.scale_width
    (B_pos (show 0 < m by omega)) hb (show 2 ≤ (p-1)/2 by omega)
  have hr : B m * ((p-1)/2) * v = C * ((p-1)/2) * u := by
    rw [mul_right_comm (B m),hfrac,mul_right_comm C]
  obtain ⟨heq,hl,hu⟩ := arithmetic ((Nat.zero_le _).trans_lt hn) hv hr
  exact ⟨h5,hk,hn,ht,hr,heq,hl,hu,hR⟩

/-- After choosing the fraction and an optional modulus lower bound, fix
m and C once for all tolerances and all sufficiently large primes. -/
theorem fixed_ray (ordered : SubsetInput) {u v : ℕ} (hu : 0 < u) (huv : u < v)
    (ha : LatinSelect.cutoff < (u:ℝ)/v) (M : ℕ) :
    ∃ m C : ℕ, 2 ≤ m ∧ M ≤ m ∧ u^2 ∣ m ∧ B m < C ∧ C < m^2 ∧ B m * v = C * u ∧
      ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
        let k := B m * ((p-1)/2)
        let n := C * ((p-1)/2)
        5 ≤ p ∧ 2 ≤ k ∧ k < n ∧ (p-1)/2 ≤ k ∧ k*v = n*u ∧
        (k:ℝ)/n = (u:ℝ)/v ∧ ⌊(u:ℝ)/v*n⌋₊ = k ∧ ⌈(u:ℝ)/v*n⌉₊ = k ∧
        ∃ L : Rectangle k n, LatinSelect.score L < ε := by
  obtain ⟨m,C,hm,hM,hd,hb,hc,hf⟩ := LatinSelect.rational_classes hu huv ha M
  exact ⟨m,C,hm,hM,hd,hb,hc,hf,widths ordered hm hb hc.le (hu.trans huv) hf⟩

/-- Qualitative conclusion at exactly u/v on arbitrarily large rectangles. -/
theorem rational_ray (ordered : SubsetInput) {u v : ℕ} (hu : 0 < u) (huv : u < v)
    (ha : LatinSelect.cutoff < (u:ℝ)/v) (ε : ℝ) (he : 0 < ε) (N : ℕ) :
    ∃ n k : ℕ, N ≤ k ∧ 2 ≤ k ∧ k < n ∧ k*v = n*u ∧
      (k:ℝ)/n = (u:ℝ)/v ∧ ∃ L : Rectangle k n, LatinSelect.score L < ε := by
  obtain ⟨m,C,_,_,_,_,_,_,allε⟩ := fixed_ray ordered hu huv ha 2
  obtain ⟨P,hP⟩ := allε ε he
  obtain ⟨p,hp,hpr,_,hN⟩ := LatinSelect.late_prime P N
  obtain ⟨_,hk,hn,ht,hc,hr,_,_,hL⟩ := hP p hp hpr
  exact ⟨_,_,hN.trans ht,hk,hn,hc,hr,hL⟩

/-- Both literal roundings on the same explicit sequence of widths. -/
theorem rounded (ordered : SubsetInput) {u v : ℕ} (hu : 0 < u) (huv : u < v)
    (ha : LatinSelect.cutoff < (u:ℝ)/v) :
    ∃ C : ℕ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
      let n := C * ((p-1)/2)
      ∀ k : ℕ, k = ⌊(u:ℝ)/v*n⌋₊ ∨ k = ⌈(u:ℝ)/v*n⌉₊ →
        2 ≤ k ∧ k < n ∧ k*v = n*u ∧ ∃ L : Rectangle k n, LatinSelect.score L < ε := by
  obtain ⟨m,C,_,_,_,hb,_,_,allε⟩ := fixed_ray ordered hu huv ha 2
  refine ⟨C,(Nat.zero_le _).trans_lt hb,fun ε he => ?_⟩
  obtain ⟨P,hP⟩ := allε ε he
  refine ⟨P,fun p hp hpr k h => ?_⟩
  obtain ⟨_,hk,hn,_,hf,_,h₁,h₂,hL⟩ := hP p hp hpr
  have eq : k = B m * ((p-1)/2) := h.elim (·.trans h₁) (·.trans h₂)
  subst k
  exact ⟨hk,hn,hf,hL⟩

end LatinRay
end
