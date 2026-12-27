module

public import Lemma036.Assign

@[expose] public section

open Finset
namespace LatinGrid

/-- The actual columns in an integer interval. -/
def sectionAt (n l r : ℕ) := univ.filter (fun p : Fin n => l ≤ p.val ∧ p.val < r)

theorem section_image {n l r : ℕ} (hr : r ≤ n) :
    (sectionAt n l r).image Fin.val = Ico l r := by
  ext t
  constructor
  · intro ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    exact mem_Ico.mpr (mem_filter.mp hp).2
  · intro ht
    have h := mem_Ico.mp ht
    exact mem_image.mpr ⟨⟨t,by omega⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem section_card {n l r : ℕ} (hr : r ≤ n) :
    (sectionAt n l r).card = r-l := by
  rw [← card_image_of_injective _ Fin.val_injective,section_image hr,Nat.card_Ico]

theorem section_mass {n l r : ℕ} (hl : l ≤ r) (hr : r ≤ n) :
    (∑ p : Fin n, if l ≤ p.val ∧ p.val < r then (1:ℚ) else 0) = (r:ℚ)-l := by
  rw [sum_boole]
  change ((sectionAt n l r).card:ℚ) = _
  rw [section_card hr,Nat.cast_sub hl]

theorem section_center {n l r : ℕ} (hr : r ≤ n) :
    (∑ p ∈ sectionAt n l r, ((p.val:ℚ)-((l:ℚ)+r-1)/2)) = 0 := by
  let f (x : ℕ) := (x:ℚ)-((l:ℚ)+r-1)/2
  let T (x : ℕ) := l+r-1-x
  have h (x : ℕ) (hx : x ∈ Ico l r) : T x ∈ Ico l r := by
    simp only [T,mem_Ico] at *
    omega
  have ht (x : ℕ) (hx : x ∈ Ico l r) : T (T x) = x := by
    simp only [T,mem_Ico] at *
    omega
  have e (x : ℕ) (hx : x ∈ Ico l r) : f x = -f (T x) := by
    have hh := mem_Ico.mp hx
    unfold f T
    rw [Nat.cast_sub (by omega : x ≤ l+r-1),Nat.cast_sub (by omega : 1 ≤ l+r)]
    push_cast
    ring
  change (∑ p ∈ sectionAt n l r, f p.val) = 0
  rw [← sum_image (f:=f) Fin.val_injective.injOn,section_image hr]
  have eq : ∑ x ∈ Ico l r, f x = ∑ x ∈ Ico l r, -f x := sum_nbij' T T h h ht ht e
  rw [sum_neg_distrib] at eq
  linarith only [eq]

namespace Strip
variable {n w : ℕ} (g : Strip n w)

def center (d : g.Idx) : ℚ := ((g.lo d:ℚ) + g.hi d - 1) / 2

theorem fiber (d : g.Idx) :
    univ.filter (fun p => g.base p = d) = sectionAt n (g.lo d) (g.hi d) := by
  ext p
  simp only [sectionAt,mem_filter,base_iff]

theorem fiber_card (d : g.Idx) :
    (univ.filter (fun p => g.base p = d)).card = g.len d := by
  rw [g.fiber, section_card (g.bounds d).2.2]
  rfl

theorem fiber_center (d : g.Idx) :
    ∑ p ∈ univ.filter (fun p => g.base p = d), ((p.val:ℚ) - g.center (g.base p)) = 0 := by
  refine (sum_congr rfl (g:=fun p : Fin n => (p.val:ℚ) - g.center d) ?_).trans ?_
  · intro p hp
    rw [(mem_filter.mp hp).2]
  rw [g.fiber]
  exact section_center (g.bounds d).2.2

end Strip
end LatinGrid
