module

public import Lemma039.Transfer

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

def regular (p : ℕ) [NeZero p] := ((LatinPhase.star p).erase 1).erase (-1)

variable {p : ℕ} [Fact p.Prime] {T : Finset (ZMod p)} {x : ZMod p}

theorem regular_count (hp : 5 ≤ p) : (regular p).card = p-3 := by
  have hm : (-1:ZMod p) ∈ (LatinPhase.star p).erase 1 :=
    mem_erase.mpr ⟨(one_ne_neg_one hp).symm, mem_star.mpr (neg_ne_zero.mpr one_ne_zero)⟩
  rw [regular, card_erase_of_mem hm, card_erase_of_mem (mem_star.mpr one_ne_zero), card_star]
  omega

theorem ratio_count (hp : 5 ≤ p) (hT : Transversal T) (hx : x ∈ T) :
    2 * ((T.erase x).image (fun y => y/x)).card = (regular p).card := by
  rw [card_image_of_injective _ (hT.ratio_injective hx), card_erase_of_mem hx, regular_count hp]
  have := hT.card
  omega

theorem ratio_sum (hT : Transversal T) (hx : x ∈ T) (f : ZMod p → ℝ) :
    ∑ y ∈ T.erase x, |f (y/x)| ≤ ∑ r ∈ regular p, |f r| := by
  have hs : ((T.erase x).image (fun y => y/x)) ⊆ regular p := by
    intro r hr
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
    obtain ⟨hne,hyt⟩ := mem_erase.mp hy
    obtain ⟨h₀,h₁,hn⟩ := hT.ratio hx hyt hne.symm
    exact mem_erase.mpr ⟨hn, mem_erase.mpr ⟨h₁,mem_star.mpr h₀⟩⟩
  have he := sum_le_sum_of_subset_of_nonneg (f := fun r => |f r|) hs
    (fun r _ _ => abs_nonneg _)
  rw [sum_image (hT.ratio_injective hx).injOn] at he
  exact he

variable {m : ℕ} [NeZero m] {E : Type*} [Fintype E] [DecidableEq E]

/-- No uniform-in-ratio hypothesis on the variation. An absolute mean over
    all regular slopes increases by at most a factor of two for each fixed x. -/
theorem transfer_sum (hp : 5 ≤ p) (hT : Transversal T) (hx : x ∈ T)
    (τ : E → E) (z : E → H m) (a c : E)
    (D : H m → ZMod p → ZMod p → ℝ) (hD : symmetricData D) {e : ℝ}
    (havg : ∑ r ∈ regular p, |variation D (z a) (z c) r| ≤ (regular p).card * e) :
    ∑ y ∈ T.erase x, |rowDataMean m T (fun q => D q.1 (q.2*x) (q.2*y)) -
      (target (symbols E T).card + mismatch τ z a c / (3*width p))| ≤
      (T.erase x).card * (|calibrationError τ a c D| + 2*e + 1/(width p)^2) := by
  have h := (ratio_sum hT hx (variation D (z a) (z c))).trans havg
  rw [← ratio_count hp hT hx,card_image_of_injective _ (hT.ratio_injective hx),
    Nat.cast_mul, Nat.cast_ofNat] at h
  refine (sum_le_sum (s := T.erase x) (g := fun y =>
    |calibrationError τ a c D| + |variation D (z a) (z c) (y/x)| + 1/(width p)^2)
    (fun y hy => transfer_bound hp hT hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm τ z a c D hD)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  linarith only [h]

end LatinPhase
end
