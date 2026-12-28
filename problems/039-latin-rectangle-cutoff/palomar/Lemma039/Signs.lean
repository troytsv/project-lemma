module

public import Lemma039.CorePhase
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

def star (p : ℕ) [NeZero p] : Finset (ZMod p) := univ.erase 0

variable {p : ℕ} {T : Finset (ZMod p)} {x y : ZMod p}

@[simp] theorem mem_star [NeZero p] : x ∈ LatinPhase.star p ↔ x ≠ 0 := by
  simp [LatinPhase.star]

theorem card_star (p : ℕ) [NeZero p] : (LatinPhase.star p).card = p - 1 := by
  rw [LatinPhase.star, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]

/-- Exactly one representative of each opposite pair, with zero omitted. -/
structure Transversal (T : Finset (ZMod p)) : Prop where
  zero_notMem : 0 ∉ T
  choose : ∀ x : ZMod p, x ≠ 0 → (x ∈ T ↔ -x ∉ T)

theorem Transversal.ne_zero (hT : Transversal T) (hx : x ∈ T) : x ≠ 0 := by
  rintro rfl
  exact hT.zero_notMem hx

theorem Transversal.neg_notMem (hT : Transversal T) (hx : x ∈ T) : -x ∉ T :=
  (hT.choose x (hT.ne_zero hx)).mp hx

theorem Transversal.sum_even [NeZero p] {R : Type*} [Semiring R]
    (hT : Transversal T) (f : ZMod p → R) (hf : ∀ z, f (-z) = f z) :
    2 * (∑ z ∈ T, f z) = ∑ z ∈ LatinPhase.star p, f z := by
  have sub : T ⊆ LatinPhase.star p := fun _ hx => mem_star.mpr (hT.ne_zero hx)
  have hsum : (∑ z ∈ LatinPhase.star p \ T, f z) = ∑ z ∈ T, f z := by
    refine sum_bij (fun z _ => -z) ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨hz₀, hzt⟩ := mem_sdiff.mp hz
      apply (hT.choose (-z) (by simpa using mem_star.mp hz₀)).mpr
      simpa using hzt
    · exact fun _ _ _ _ h => neg_injective h
    · intro z hz
      refine ⟨-z, mem_sdiff.mpr ⟨mem_star.mpr ?_, hT.neg_notMem hz⟩, neg_neg z⟩
      simpa using hT.ne_zero hz
    · exact fun z _ => (hf z).symm
  rw [two_mul, ← sum_sdiff sub, hsum]

theorem Transversal.card [NeZero p] (hT : Transversal T) : 2 * T.card = p - 1 := by
  simpa [card_star] using hT.sum_even (fun _ => (1 : ℕ)) (fun _ => rfl)

section Prime
variable [Fact p.Prime]

theorem exists_transversal (hp : 5 ≤ p) : ∃ T : Finset (ZMod p), Transversal T := by
  refine ⟨univ.filter (fun z : ZMod p => z.val < (-z).val), ?_⟩
  constructor
  · simp
  · intro z hz
    have hne : z.val ≠ (-z).val := by
      intro he
      have he' : (-1 : ZMod p) = 1 := by
        apply mul_right_cancel₀ hz
        simpa only [neg_one_mul, one_mul] using (ZMod.val_injective p he).symm
      have := ZMod.neg_one_eq_one_iff.mp he'
      omega
    simp only [mem_filter, mem_univ, true_and, neg_neg]
    omega

theorem Transversal.ratio (hT : Transversal T) (hx : x ∈ T) (hy : y ∈ T)
    (hxy : x ≠ y) : y / x ≠ 0 ∧ y / x ≠ 1 ∧ y / x ≠ -1 := by
  have hx₀ := hT.ne_zero hx
  refine ⟨div_ne_zero (hT.ne_zero hy) hx₀, ?_, ?_⟩
  · intro h
    apply hxy.symm
    simpa only [one_mul] using (div_eq_iff hx₀).mp h
  · intro h
    have he : y = -x := by simpa only [neg_one_mul] using (div_eq_iff hx₀).mp h
    exact hT.neg_notMem hx (he ▸ hy)

theorem Transversal.ratio_injective (hT : Transversal T) (hx : x ∈ T) :
    Function.Injective (fun z : ZMod p => z / x) :=
  fun _ _ h => (div_left_inj₀ (hT.ne_zero hx)).mp h

theorem sum_star_mul {R : Type*} [AddCommMonoid R] (hx : x ≠ 0) (f : ZMod p → R) :
    (∑ j ∈ LatinPhase.star p, f (j * x)) = ∑ s ∈ LatinPhase.star p, f s := by
  refine sum_bij (fun j _ => j * x) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ hj => mem_star.mpr (mul_ne_zero (mem_star.mp hj) hx)
  · exact fun _ _ _ _ h => mul_right_cancel₀ hx h
  · intro s hs
    exact ⟨s / x, mem_star.mpr (div_ne_zero (mem_star.mp hs) hx), div_mul_cancel₀ s hx⟩

end Prime
end LatinPhase
end
