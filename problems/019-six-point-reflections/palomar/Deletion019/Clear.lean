module

public import Deletion019.NormalizePath

@[expose] public section

namespace Score27Path
open Finset Modular019
variable {S K : Type*} [CommRing S] [DecidableEq S] [Field K] [DecidableEq K]

theorem ExactScores.of_image (A : Finset S) (f : S → K)
    (inj : Function.Injective f) (comm : ∀ a b, f (2*a-b) = 2*f a-f b)
    (H : ExactScores (A.image f)) : ExactScores A := by
  have ct (B : Finset S) : (reflections (B.image f)).card = (reflections B).card := by
    have key : reflections (B.image f) = (reflections B).image f := by
      ext z
      rw [mem_reflections,mem_image]
      constructor
      · rintro ⟨a,ha,b,hb,rfl⟩
        obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
        exact ⟨_,mem_reflections.mpr ⟨s,hs,t,ht,rfl⟩,comm s t⟩
      · rintro ⟨v,hv,rfl⟩
        obtain ⟨s,hs,t,ht,rfl⟩ := mem_reflections.mp hv
        exact ⟨_,mem_image_of_mem _ hs,_,mem_image_of_mem _ ht,(comm s t).symm⟩
    rw [key,card_image_of_injective _ inj]
  constructor
  · exact (card_image_of_injective _ inj).symm.trans H.card
  · intro a ha b hb c hc he
    have eq : a = 2*b-c := by linear_combination he
    apply inj
    apply H.free (f a) (mem_image_of_mem _ ha) (f b) (mem_image_of_mem _ hb)
      (f c) (mem_image_of_mem _ hc)
    rw [eq,comm]
    ring
  · exact (ct A).symm.trans H.score
  · intro z hz
    have h := H.erased (f z) (mem_image_of_mem _ hz)
    rwa [← image_erase inj,ct] at h

/-- Clearing denominators works for any finite rational set before imposing a shape. -/
theorem clear_denominators (B : Finset ℚ) :
    ∃ d : ℕ, d ≠ 0 ∧ ∃ I : Finset ℤ,
      I.image (fun k : ℤ => (k : ℚ)) = B.image (fun q => (d : ℚ)*q) := by
  induction B using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,∅,by simp⟩
  | @insert a B _ ih =>
    obtain ⟨d,hd,I,hI⟩ := ih
    have hden : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hnum : (a.num : ℚ) = a * (a.den : ℚ) := (div_eq_iff hden).mp a.num_div_den
    refine ⟨d*a.den,mul_ne_zero hd a.den_nz,
      insert ((d : ℤ)*a.num) (I.image (fun k => k*(a.den : ℤ))),?_⟩
    rw [image_insert,image_insert]
    have key : (((d : ℤ)*a.num : ℤ) : ℚ) = ((d*a.den : ℕ) : ℚ)*a := by
      push_cast
      rw [hnum]
      ring
    rw [key]
    have hm := congrArg (fun T : Finset ℚ => T.image fun q => q*(a.den : ℚ)) hI
    simp only [image_image,Function.comp_def,Int.cast_mul,Int.cast_natCast] at hm ⊢
    rw [hm]
    have eq : (fun q : ℚ => d*q*a.den) = (fun q : ℚ => ((d*a.den : ℕ) : ℚ)*q) := by
      funext q
      push_cast
      ring
    rw [eq]

theorem exact_integer_lift (B : Finset ℚ) (H : ExactScores B) :
    ∃ d : ℕ, d ≠ 0 ∧ ∃ I : Finset ℤ,
      I.image (fun k : ℤ => (k : ℚ)) = B.image (fun q => (d : ℚ)*q) ∧ ExactScores I := by
  obtain ⟨d,hd,I,hI⟩ := clear_denominators B
  have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  refine ⟨d,hd,I,hI,ExactScores.of_image I (fun k : ℤ => (k : ℚ)) Int.cast_injective ?_ ?_⟩
  · intro a b
    push_cast
    rfl
  · rw [hI]
    exact H.map _ (fun _ _ he => mul_left_cancel₀ hd' he) (by intros; ring)

#print axioms ExactScores.of_image
#print axioms clear_denominators
#print axioms exact_integer_lift
end Score27Path
