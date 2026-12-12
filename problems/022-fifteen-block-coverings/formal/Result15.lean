import Sparse15
import Inverse15
import Build15
import Rank15

open Finset
namespace Stars15.Inverse

theorem sparse : SparseCeiling := Model.sparse_le_nine

theorem rigidity : Rigidity := restore sparse

theorem fractional (s : Family) (w : Edge → ℝ)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (hw : ∀ p ∈ s, 0 ≤ w p) (hc : ∀ x, (∑ p ∈ s with x ∈ p, w p) ≤ 1) :
    ∑ p ∈ s, w p ≤ 27/8 := by
  have b := ceiling sparse s (fun p => 24*w p) hi
    (fun p hp => mul_nonneg (by norm_num) (hw p hp)) (by
      intro x
      rw [← mul_sum]
      linarith [hc x])
  rw [← mul_sum] at b
  linarith

theorem divisible (v k : ℕ) (hv : 2 ≤ v) (hk : 0 < k) (hr : 8*v = 27*k) :
    (∃ B : Fin 15 → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
       (∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)) ↔ 24 ∣ k :=
  exact_ratio sparse v k hv hk hr

theorem physical (v k : ℕ) (hv : 2 ≤ v)
    (B : Fin 15 → Finset (Fin v)) (cap : ∀ i, (B i).card ≤ k)
    (cover : ∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) :
    ∃ (A : Family) (n : Edge → ℕ), (∀ p ∈ A, ∀ q ∈ A, (p ∩ q).Nonempty) ∧
      (∀ i : Site, (∑ p ∈ A with i ∈ p, n p) ≤ k) ∧ (∑ p ∈ A, n p) = v := by
  let P (x : Fin v) : Edge := univ.filter fun i => x ∈ B i
  let A := univ.image P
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
  have meet : ∀ p ∈ A, ∀ q ∈ A, (p ∩ q).Nonempty := by
    intro p hp q hq
    obtain ⟨x, _, rfl⟩ := mem_image.mp hp
    obtain ⟨y, _, rfl⟩ := mem_image.mp hq
    obtain ⟨i, hx, hy⟩ := common x y
    exact ⟨i, mem_inter.mpr ⟨by simp [P, hx], by simp [P, hy]⟩⟩
  have count (T : Family) :
      (∑ p ∈ T, n p) = (univ.filter fun x => P x ∈ T).card :=
    sum_card_fiberwise_eq_card_filter univ T P
  refine ⟨A,n,meet,?_,?_⟩
  · intro i
    have same : (univ.filter fun x => P x ∈ star A i) = B i := by
      ext x
      simp only [star, mem_filter, mem_univ, support, true_and]
      simp [P]
    change (∑ p ∈ star A i, n p) ≤ k
    rw [count,same]
    exact cap i
  · rw [count]
    simp [support]

theorem maximum (k v : ℕ) (hv : 2 ≤ v) (hk : 0 < k)
    (B : Fin 15 → Finset (Fin v)) (cap : ∀ i, (B i).card ≤ k)
    (cover : ∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) :
    8*v ≤ 27*k := by
  obtain ⟨A,n,hi,hc,mass⟩ := physical v k hv B cap cover
  have kk : 0 < (k : ℝ) := by exact_mod_cast hk
  have h := fractional A (fun p => (n p : ℝ)/k) hi
    (by intros; positivity) (by
      intro x
      rw [← sum_div,← Nat.cast_sum,div_le_iff₀ kk,one_mul]
      exact_mod_cast hc x)
  rw [← sum_div,← Nat.cast_sum,mass,div_le_iff₀ kk] at h
  have : 8*(v : ℝ) ≤ 27*k := by linarith
  exact_mod_cast this


#print axioms fractional
#print axioms divisible
end Stars15.Inverse
