module
public import L14.Sparse
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma

@[expose] public section
open Finset L14
namespace Mills018

/-- A family of at most fourteen blocks of size at most k covering every pair of
distinct points on a labelled v-point set. -/
def Admits (k v : ℕ) : Prop :=
  ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
    (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i

def exceptional : Finset ℕ := {1,2,6,7,11,14,15,18,19}
def target (k : ℕ) : ℕ := 23*k/7 - if k%21 ∈ exceptional then 1 else 0

theorem counts_of_cover {k v : ℕ} (hv : 2 ≤ v) (h : Admits k v) :
    ∃ (s : Finset Edge) (n : Edge → ℕ), Intersecting s ∧ (∑ p ∈ s,n p) = v ∧
      ∀ i : Fin 14, (∑ p ∈ s, if i ∈ p then n p else 0) ≤ k := by
  classical
  obtain ⟨b,hb,B,hs,cover⟩ := h
  let P (x : Fin v) : Edge := univ.filter fun i => ∃ j : Fin b, j.val = i.val ∧ x ∈ B j
  have pm (x : Fin v) (j : Fin b) : Fin.castLE hb j ∈ P x ↔ x ∈ B j := by
    simp only [P, mem_filter, mem_univ, true_and]
    change (∃ l : Fin b, l.val = j.val ∧ x ∈ B l) ↔ x ∈ B j
    constructor
    · rintro ⟨l,hl,hx⟩; rwa [Fin.ext hl] at hx
    · intro hx; exact ⟨j,rfl,hx⟩
  have common (x y : Fin v) : ∃ i, x ∈ B i ∧ y ∈ B i := by
    by_cases hxy : x = y
    · subst y
      let z : Fin v := ⟨if x.val = 0 then 1 else 0, by split <;> omega⟩
      have hxz : x ≠ z := by
        intro he
        have := congrArg Fin.val he
        dsimp [z] at this
        split at this <;> omega
      obtain ⟨i,hx,_⟩ := cover x z hxz
      exact ⟨i,hx,hx⟩
    · exact cover x y hxy
  let s := univ.image P
  let n (p : Edge) := (univ.filter fun x => P x = p).card
  have fibers (t : Finset Edge) :
      (∑ p ∈ t, n p) = (univ.filter fun x => P x ∈ t).card :=
    sum_card_fiberwise_eq_card_filter univ t P
  refine ⟨s,n,?_,?_,?_⟩
  · intro p hp q hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    obtain ⟨y,_,rfl⟩ := mem_image.mp hq
    obtain ⟨i,hx,hy⟩ := common x y
    exact ⟨Fin.castLE hb i,mem_inter.mpr ⟨(pm x i).mpr hx,(pm y i).mpr hy⟩⟩
  · rw [fibers]; simp [s]
  · intro i
    rw [← sum_filter,fibers]
    simp only [mem_filter, s, mem_image, mem_univ, true_and, exists_apply_eq_apply, true_and]
    by_cases ib : i.val < b
    · let j : Fin b := ⟨i.val,ib⟩
      have eq : Fin.castLE hb j = i := Fin.ext rfl
      have filt : (univ.filter fun x => i ∈ P x) = B j := by
        ext x; rw [mem_filter, ← eq, pm]; simp
      rw [filt]; exact hs j
    · have empty : (univ.filter fun x => i ∈ P x) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨j,hj,_⟩ := (mem_filter.mp (mem_filter.mp hx).2).2
        exact ib (hj ▸ j.isLt)
      simp [empty]

theorem cover_of_types {ι : Type} [Fintype ι] [DecidableEq ι]
    (inc : ι → Fin 14 → Bool) (n : ι → ℕ) {k v : ℕ}
    (mass : ∑ a, n a = v)
    (cap : ∀ i, ∑ a ∈ univ.filter (fun a => inc a i), n a ≤ k)
    (meet : ∀ a b, ∃ i, inc a i = true ∧ inc b i = true) : Admits k v := by
  classical
  let X := Σ a : ι, Fin (n a)
  have card : Fintype.card X = v := by simpa [X] using mass
  let e : X ≃ Fin v := Fintype.equivFinOfCardEq card
  let part (i : Fin 14) := (univ.filter (fun a : ι => inc a i)).sigma (fun a => (univ : Finset (Fin (n a))))
  let B (i : Fin 14) := (part i).map e.toEmbedding
  refine ⟨14, le_rfl, B, ?_, ?_⟩
  · intro i; simpa [B,part,X,Finset.card_sigma] using cap i
  · intro x y _
    obtain ⟨i,hx,hy⟩ := meet (e.symm x).1 (e.symm y).1
    refine ⟨i,mem_map.mpr ⟨e.symm x,?_,e.apply_symm_apply x⟩,
      mem_map.mpr ⟨e.symm y,?_,e.apply_symm_apply y⟩⟩
    · simpa [part,X,Finset.mem_sigma] using hx
    · simpa [part,X,Finset.mem_sigma] using hy

end Mills018
