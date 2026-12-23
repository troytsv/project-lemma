module

public import Lemma031.Count

@[expose] public section

open Finset
namespace Stars15.Envelope.Boundary
open Stars15.Inverse

variable {v k : ℕ}

def pattern (B : Fin 15 → Finset (Fin v)) (x : Fin v) : Edge :=
  univ.filter fun i => x ∈ B i

def types (B : Fin 15 → Finset (Fin v)) := univ.image (pattern B)

/- Strengthen Inverse.physical from Result15 to retain the exact image and counts. -/
theorem count (B : Fin 15 → Finset (Fin v)) (hv : 2 ≤ v) (cap : ∀ i, (B i).card ≤ k)
    (cover : ∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) :
    Physical (types B) (fun p => (univ.filter fun x => pattern B x = p).card) v k := by
  let P := pattern B
  let A := types B
  let n (p : Edge) := (univ.filter fun x => P x = p).card
  have support (x : Fin v) : P x ∈ A := mem_image_of_mem P (mem_univ x)
  have common (x y : Fin v) : ∃ i, x ∈ B i ∧ y ∈ B i := by
    by_cases he : x = y
    · subst y
      let z : Fin v := ⟨if x.val = 0 then 1 else 0, by split <;> omega⟩
      have hxz : x ≠ z := by
        intro e
        have := congrArg Fin.val e
        dsimp [z] at this
        split at this <;> omega
      obtain ⟨i, hi, _⟩ := cover x z hxz
      exact ⟨i, hi, hi⟩
    · exact cover x y he
  have totals (T : Family) :
      (∑ p ∈ T, n p) = (univ.filter fun x => P x ∈ T).card :=
    sum_card_fiberwise_eq_card_filter univ T P
  change Physical A n v k
  constructor
  · intro p hp q hq
    obtain ⟨x, _, rfl⟩ := mem_image.mp hp
    obtain ⟨y, _, rfl⟩ := mem_image.mp hq
    obtain ⟨i, hx, hy⟩ := common x y
    exact ⟨i, mem_inter.mpr ⟨by simp [pattern, hx], by simp [pattern, hy]⟩⟩
  · intro p hp
    obtain ⟨x, _, rfl⟩ := mem_image.mp hp
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  · rw [totals]; simp [support]
  · intro i
    have same : (univ.filter fun x => P x ∈ star A i) = B i := by
      ext x
      simp only [star, mem_filter, mem_univ, support, true_and]
      simp [P,pattern]
    rw [totals,same]
    exact cap i

end Stars15.Envelope.Boundary
