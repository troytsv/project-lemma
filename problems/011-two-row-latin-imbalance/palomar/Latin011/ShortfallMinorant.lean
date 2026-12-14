module

public import Latin011.ShortfallCell
public import Latin011.ShortfallTables

@[expose] public section

open LatinShortfall

namespace LatinFullKernel
open Data

abbrev Weight := ℕ × ℕ × ℕ

def score (terms : List Weight) (a b : ℕ → ℚ) : ℚ :=
  (terms.map fun e => (e.2.2 : ℚ) * (a e.1 * b e.2.1 + a e.2.1 * b e.1)).sum

def knot (i : ℕ) : ℚ := val i
def profile (i k : ℕ) : ℚ := corr k i

theorem cast_height (i j : ℕ) :
    (height i j : ℚ) = 1492992 * (knot i + knot j) + score terms (profile i) (profile j) := by
  unfold height knot score profile
  push_cast
  simp [List.map_map, Function.comp_def]

theorem patch_score (w : List Weight) (s t : ℚ) (a a' b b' : ℕ → ℚ) :
    patchValue s t (score w a b) (score w a b') (score w a' b) (score w a' b') =
      score w (fun k => blend s (a k) (a' k)) (fun k => blend t (b k) (b' k)) := by
  induction w with
  | nil => simp [score, patchValue, blend]
  | cons e w ih =>
    simp only [score, List.map_cons, List.sum_cons] at ih ⊢
    unfold patchValue blend at *
    linear_combination ih

theorem expanded_patch (s t : ℚ) (i j : ℕ) :
    patchValue s t (height i j) (height i (j+1)) (height (i+1) j) (height (i+1) (j+1)) =
      1492992 * (blend s (knot i) (knot (i+1)) + blend t (knot j) (knot (j+1))) +
      score terms (fun k => blend s (profile i k) (profile (i+1) k))
        (fun k => blend t (profile j k) (profile (j+1) k)) := by
  simp only [cast_height]
  rw [← patch_score]
  unfold patchValue blend
  ring

private theorem vertex (cert : MeshBounds) (i j : ℕ) (hi : i < 49) (hj : j < 49) :
    48 * (height i j : ℚ) / 149299200000 ≤ max 0 (32 - (i : ℚ) - j) := by
  have h := cert.vertices ⟨i, hi⟩ ⟨j, hj⟩
  change 48 * height i j ≤ 149299200000 * max 0 (32 - (i : ℤ) - j) at h
  apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 149299200000)).mpr
  rw [mul_comm (max _ _)]
  exact_mod_cast h

private theorem diagonal (cert : MeshBounds) (i j : ℕ) (hij : i+j = 31) :
    48 * (height i j : ℚ) / 149299200000 +
    48 * (height (i+1) (j+1) : ℚ) / 149299200000 ≤ 0 := by
  have h := cert.diagonals ⟨i, by omega⟩
  change height i (31-i) + height (i+1) (32-i) ≤ 0 at h
  rw [show 31-i=j by omega, show 32-i=j+1 by omega] at h
  have h' : (height i j : ℚ) + height (i+1) (j+1) ≤ 0 := by exact_mod_cast h
  linarith

/-- Full continuous cell inequality in rational local coordinates. -/
theorem patch_bound (cert : MeshBounds) (i j : ℕ) (hi : i < 48) (hj : j < 48) (s t : ℚ)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    patchValue s t (height i j) (height i (j+1)) (height (i+1) j) (height (i+1) (j+1)) /
      149299200000 ≤ max 0 ((2:ℚ)/3 - (i+s)/48 - (j+t)/48) := by
  let z : ℤ := 32 - (i : ℤ) - j
  have zq : (z : ℚ) = 32 - (i : ℚ) - j := by simp [z]
  let v (i j : ℕ) : ℚ := 48 * (height i j : ℚ) / 149299200000
  have v00 := vertex cert i j (by omega) (by omega)
  have v01 := vertex cert i (j+1) (by omega) (by omega)
  have v10 := vertex cert (i+1) j (by omega) (by omega)
  have v11 := vertex cert (i+1) (j+1) (by omega) (by omega)
  have h := shortfall_cell s t (v i j) (v i (j+1)) (v (i+1) j) (v (i+1) (j+1))
    z hs hs' ht ht' (by simpa [zq,v] using v00)
    (by rw [zq]; convert v01 using 2; push_cast; ring)
    (by rw [zq]; convert v10 using 2; push_cast; ring)
    (by rw [zq]; convert v11 using 2; push_cast; ring)
    (by intro hz; exact diagonal cert i j (by dsimp [z] at hz; omega))
  rw [zq] at h
  have hscale : patchValue s t (v i j) (v i (j+1)) (v (i+1) j) (v (i+1) (j+1)) =
      48 * (patchValue s t (height i j) (height i (j+1)) (height (i+1) j) (height (i+1) (j+1)) /
      149299200000) := by unfold v patchValue blend; ring
  rw [hscale] at h
  have eq : (2:ℚ)/3 - (i+s)/48 - (j+t)/48 = (32-i-j-s-t)/48 := by ring
  calc
    _ ≤ max 0 (32-(i:ℚ)-j-s-t)/48 := by linarith
    _ = _ := by rw [eq, ← max_div_div_right (by norm_num : (0:ℚ) ≤ 48)]; norm_num

end LatinFullKernel
