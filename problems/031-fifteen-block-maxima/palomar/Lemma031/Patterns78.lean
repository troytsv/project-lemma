module

public import Lemma031.Build15

@[expose] public section

open Finset
namespace Stars15.Small

/-- Indexed sets may be empty or repeated. -/
def Fits (m v k : ℕ) : Prop :=
  ∃ B : Fin m → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
    ∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i

variable {m n v k : ℕ}

theorem restrict (h : Fits m n k) (le : v ≤ n) : Fits m v k := by
  obtain ⟨B,sz,cover⟩ := h
  let f : Fin v ↪ Fin n := Fin.castLEEmb le
  let R (i : Fin m) := univ.filter fun x => f x ∈ B i
  refine ⟨R,?_,?_⟩
  · intro i
    have sub : (R i).map f ⊆ B i := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      exact (mem_filter.mp hx).2
    have h := card_le_card sub
    rw [card_map] at h
    exact h.trans (sz i)
  intro x y ne
  obtain ⟨i,hx,hy⟩ := cover (f x) (f y) (f.injective.ne ne)
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,mem_filter.mpr ⟨mem_univ _,hy⟩⟩

theorem add_sets (h : Fits m v k) (le : m ≤ n) : Fits n v k := by
  obtain ⟨B,sz,cover⟩ := h
  let D (i : Fin n) := if b : i.val < m then B ⟨i.val,b⟩ else ∅
  refine ⟨D,fun i => ?_,?_⟩
  · dsimp only [D]
    split
    · exact sz _
    simp
  intro x y ne
  obtain ⟨i,hx,hy⟩ := cover x y ne
  exact ⟨⟨i.val,i.isLt.trans_le le⟩,by simpa [D] using hx,by simpa [D] using hy⟩

theorem pad_sets (h : Fits m v k) (le : k ≤ v) :
    ∃ B : Fin m → Finset (Fin v), (∀ i, (B i).card = k) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i := by
  obtain ⟨B,sz,cover⟩ := h
  have enough : k ≤ Fintype.card (Fin v) := by simpa using le
  choose D incl eq using fun i => (B i).exists_superset_card_eq (sz i) enough
  refine ⟨D,eq,?_⟩
  intro x y ne
  obtain ⟨i,hx,hy⟩ := cover x y ne
  exact ⟨i,incl i hx,incl i hy⟩

/-- Make a new point for each copy of each membership list. -/
theorem assemble_exact (types : Fin n → List ℕ) (mult : Fin n → ℕ)
    (meet : ∀ j l, ∃ i : Fin m, i.val ∈ types j ∧ i.val ∈ types l)
    (size : (∑ j, mult j) = v) :
    ∃ B : Fin m → Finset (Fin v), (∀ i, (B i).card =
        ∑ j ∈ univ.filter (fun j => i.val ∈ types j), mult j) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i := by
  let X := Σ j : Fin n, Fin (mult j)
  have card : Fintype.card X = v := by
    simp only [X,Fintype.card_sigma,Fintype.card_fin,size]
  let e : X ≃ Fin v := Fintype.equivFinOfCardEq card
  let part (i : Fin m) := (univ.filter fun j => i.val ∈ types j).sigma
    (fun j => (univ : Finset (Fin (mult j))))
  let B (i : Fin m) := (part i).map e.toEmbedding
  refine ⟨B, ?_, ?_⟩
  · intro i
    unfold B part
    rw [card_map,card_sigma]
    simp only [card_univ,Fintype.card_fin]
  intro x y _
  obtain ⟨i,hx,hy⟩ := meet (e.symm x).1 (e.symm y).1
  refine ⟨i, mem_map.mpr ⟨e.symm x, ?_, e.apply_symm_apply x⟩,
    mem_map.mpr ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · exact Finset.mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩, mem_univ _⟩
  · exact Finset.mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,hy⟩, mem_univ _⟩

theorem assemble (types : Fin n → List ℕ) (mult : Fin n → ℕ)
    (meet : ∀ j l, ∃ i : Fin m, i.val ∈ types j ∧ i.val ∈ types l)
    (loads : (∑ j, mult j) = v ∧
      ∀ i : Fin m, (∑ j ∈ univ.filter (fun j => i.val ∈ types j), mult j) ≤ k) :
    Fits m v k := by
  obtain ⟨B,c,h⟩ := assemble_exact types mult meet loads.1
  exact ⟨B,fun i => (c i).le.trans (loads.2 i),h⟩

end Stars15.Small
