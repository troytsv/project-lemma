import Lower78

open Finset
namespace Stars15.Small

/-- Distinct blocks of exactly the prescribed size. -/
def sizes (v k : ℕ) : Set ℕ :=
  {n | ∃ A : Finset (Finset (Fin v)), A.card = n ∧ (∀ S ∈ A, S.card = k) ∧
    ∀ x y, x ≠ y → ∃ S ∈ A, x ∈ S ∧ y ∈ S}

theorem minimum {v k : ℕ}
    (threshold : ∀ m, (∃ B : Fin m → Finset (Fin v),
      (∀ i, (B i).card = k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) ↔ 16 ≤ m) :
    IsLeast (sizes v k) 16 := by
  have lo : ∀ n ∈ sizes v k, 16 ≤ n := by
    rintro n ⟨A,ac,sz,meet⟩
    let e : A ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using ac)
    apply (threshold n).mp
    refine ⟨fun i => (e.symm i).val,fun i => sz _ (e.symm i).property,?_⟩
    intro x y ne
    obtain ⟨S,hS,hx,hy⟩ := meet x y ne
    exact ⟨e ⟨S,hS⟩,by simpa using hx,by simpa using hy⟩
  refine ⟨?_,fun n hn => lo n hn⟩
  obtain ⟨B,sz,meet⟩ := (threshold 16).mpr le_rfl
  let A := univ.image B
  have ok : A.card ∈ sizes v k := by
    refine ⟨A,rfl,?_,?_⟩
    · intro S h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact sz i
    intro x y ne
    obtain ⟨i,hx,hy⟩ := meet x y ne
    exact ⟨B i,mem_image_of_mem B (mem_univ _),hx,hy⟩
  have c : A.card = 16 :=
    le_antisymm (card_image_le.trans (by simp)) (lo A.card ok)
  exact c ▸ ok

theorem minimum57 : IsLeast (sizes 57 17) 16 := minimum sixteen57
theorem minimum87 : IsLeast (sizes 87 26) 16 := minimum sixteen87

end Stars15.Small
