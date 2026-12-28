module

public import Lemma039.Readback
public import Lemma039.GridMass

@[expose] public section

open Finset
namespace LatinGrid

def price {k n : ℕ} (P : Layout k n) (T : Grid k n) (ω : Fin k → Leap k) :=
  raw (shaken P ω) + 4*k*n*(#(marks P T ω):ℚ)

theorem expected_price {a b k n : ℕ} [NeZero a] [NeZero b] [NeZero k]
    (h : a+b=k) (hw : 4*k+2 ≤ n) (hn : k^3 ≤ n^2)
    (ha : sigma a ≤ 4) (hb : sigma b ≤ 4)
    (e : Fin k ≃ GroupIndex a b) :
    avg (fun z : Choices a b n => avg (price (stack e z) (grid e z))) ≤
      79*(n:ℚ)^3 := by
  have hs : avg (fun z : Choices a b n =>
      avg (fun ω => raw (shaken (stack e z) ω))) ≤ 48*(n:ℚ)^3 := by
    refine (ave_mono (fun z => shake_raw (stack e z) hn)).trans ?_
    rw [ave_add,ave_const]
    linarith only [stack_cost h (by omega : k ≤ n) ha hb e]
  have hc := grid_marks (by omega : 2*k ≤ n) h e
  have ht := mul_le_mul_of_nonneg_left hc (show 0 ≤ 4*(k:ℚ)*n by positivity)
  have h4 : (4:ℚ)*k ≤ n := by exact_mod_cast (show 4*k ≤ n by omega)
  have h3 : (k:ℚ)^3 ≤ (n:ℚ)^2 := by exact_mod_cast hn
  have h₁ := mul_le_mul_of_nonneg_right h4 (sq_nonneg (n:ℚ))
  have h₂ := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α:=ℚ) n)
  unfold price
  simp only [ave_add,ave_mul]
  linarith only [hs,ht,h₁,h₂]

/-- The short bound on genuine Latin rectangles. -/
theorem centers (k n : ℕ) (hk : 2 ≤ k) (hw : 4*k+2 ≤ n) (hn : k^3 ≤ n^2) :
    ∃ R : LatinRectangle.Rectangle k n, LatinRectangle.imbalance R ≤ 79*(n:ℚ)^3 := by
  obtain ⟨a,b,h₁,h₂,h,ha,hb⟩ := good_split k hk
  let _ : NeZero a := ⟨h₁.ne'⟩
  let _ : NeZero b := ⟨h₂.ne'⟩
  let _ : NeZero k := ⟨by omega⟩
  let e := index h
  obtain ⟨z,hz⟩ := ave_has
    (fun z : Choices a b n => avg (price (stack e z) (grid e z)))
  obtain ⟨ω,hω⟩ := ave_has (price (stack e z) (grid e z))
  obtain ⟨R,hR⟩ := repair hw _ _ (marks_cover (stack e z) (grid e z) ω)
  exact ⟨R,hR.trans (hω.trans (hz.trans (expected_price h hw hn ha hb e)))⟩

/-- A row as displayed reads column → symbol. The inverse row locates a symbol. -/
theorem latin_entries (k n : ℕ) (hk : 2 ≤ k) (hw : 4*k+2 ≤ n) (hn : k^3 ≤ n^2) :
    ∃ L : Fin k → Equiv.Perm (Fin n),
      (∀ j, Function.Injective (fun i => L i j)) ∧
      (∑ x, ∑ y, if x < y then
        |(∑ i, |(((L i).symm x).val:ℚ) - ((L i).symm y).val|) -
          k*((n:ℚ)+1)/3| else 0) ≤ 79*(n:ℚ)^3 := by
  obtain ⟨R, hR⟩ := centers k n hk hw hn
  refine ⟨fun i => (R.pos i).symm,?_,?_⟩
  · intro j i l he
    change (R.pos i).symm j = (R.pos l).symm j at he
    apply R.distinctColumns ((R.pos i).symm j)
    change (R.pos i) ((R.pos i).symm j) = (R.pos l) ((R.pos i).symm j)
    rw [Equiv.apply_symm_apply,he,Equiv.apply_symm_apply]
  · exact hR

end LatinGrid
