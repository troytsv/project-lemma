module

public import Lemma039.RateTail
public import Lemma039.RateScale
public import Lemma039.RateWire

@[expose] public section

open LatinPhase LatinCalibration
noncomputable section
namespace LatinBridge

/-- With C classes fix q = 2C and η = 1/(2C) before choosing p.
The strip parameter s and the price parameter t = s² depend on n. -/
structure Ready (E : Type) [Fintype E] (p n s : ℕ) (δ : ℝ) : Prop where
  field : cutoff E ≤ width p
  rise : lipK E ^ 2 ≤ (1/(2*(Fintype.card E:ℝ)))^2 * width p
  pos : 0 < s
  room : Fintype.card E ≤ s
  margin : spread E ≤ s
  cheap : 512 * (262144 * ((2 * Fintype.card E : ℕ):ℝ)^2) ≤ δ*s
  lower : (s-1)^4 < n
  upper : n ≤ s^4
  compare : s^4 ≤ 16*n
  fits : 4 * LatinGrid.width (2 * Fintype.card E) s ≤ n
  exponential : n ≤ 2^(6*s-1)

theorem choose_scale (E : Type) [Fintype E] [Nonempty E] {δ : ℝ} (hd : 0 < δ) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → ∀ n : ℕ, width p ≤ 2*(n:ℝ) →
      ∃ s : ℕ, Ready E p n s δ := by
  let C := Fintype.card E
  let a : ℕ := 262144*(2*C)^2
  obtain ⟨H,hH⟩ := exists_nat_gt (512*(a:ℝ)/δ)
  obtain ⟨D,hD⟩ := exists_nat_gt (spread E)
  let M := max H (max D (max C (64*a)))
  obtain ⟨N₀,h₀⟩ := after_width (cutoff E)
  have hC : 0 < (Fintype.card E:ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨N₁,h₁⟩ := after_square (lipK E) (show (0:ℝ) < 1/(2*Fintype.card E) by positivity)
  obtain ⟨N₂,h₂⟩ := after_width (2*(M:ℝ)^4 + 1)
  refine ⟨max N₀ (max N₁ N₂),fun p hp n hn => ?_⟩
  obtain ⟨h₀p,hpp⟩ := max_le_iff.mp hp
  obtain ⟨h₁p,h₂p⟩ := max_le_iff.mp hpp
  have hMn : M^4 < n := by
    have hh : (M:ℝ)^4 < n := by linarith only [hn,h₂ p h₂p]
    exact_mod_cast hh
  obtain ⟨s,hMs,hs,hl,hu,hc,hw,he⟩ :=
    fourth_scale (q:=2*C) hMn (show 64*a ≤ M by unfold M; omega)
  have hDs : (D:ℝ) ≤ s := by exact_mod_cast (show D ≤ s by omega)
  refine ⟨s,h₀ p h₀p,h₁ p h₁p,hs,show C ≤ s by omega,hD.le.trans hDs,?_,hl,hu,hc,hw,he⟩
  have hHs : (H:ℝ) ≤ s := by exact_mod_cast (show H ≤ s by omega)
  have hx := (div_lt_iff₀' hd).mp (lt_of_lt_of_le hH hHs)
  simpa only [a,C,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hx.le

end LatinBridge
end
