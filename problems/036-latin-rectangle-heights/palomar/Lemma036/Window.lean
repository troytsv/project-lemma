module

public import Lemma036.Rush

@[expose] public section

open Finset
namespace LatinGrid
variable {n m s : ℕ} [NeZero m]

def quota (s m n l r : ℕ) := ((r:ℚ)-l + 1280*s)*m / ((n:ℚ)-1)

def window {ι : Type} [Fintype ι] (P : Rows ι n) (x : Fin n) (l r : ℕ) : ℚ :=
  ∑ i, if l ≤ (P i x).val ∧ (P i x).val < r then (1:ℚ) else 0

def central (s : ℕ) (x : Fin n) (p : Route m) (l r : ℕ) :=
  univ.filter fun j => (l:ℚ) ≤ locus x p j + 640*s ∧ locus x p j ≤ (r:ℚ) + 640*s

theorem central_mass (s : ℕ) (x : Fin n) (p : Route m) (hmn : m < n) {l r : ℕ} (hl : l ≤ r) :
    ((central s x p l r).card:ℚ) ≤ 1 + quota s m n l r := by
  have hp := NeZero.pos m
  have hn : 0 < (n:ℚ)-1 := by
    rw [sub_pos]
    exact_mod_cast (show 1 < n by omega)
  have hr : 0 ≤ (r:ℚ) - l := sub_nonneg.mpr (by exact_mod_cast hl)
  rw [← card_image_of_injective _ (tier_inj p)]
  unfold quota
  apply spread_count _ _ (by positivity)
  intro u hu v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  have h : locus x p i - locus x p j ≤ (r:ℚ)-l + 1280*s := by
    linarith only [(mem_filter.mp hi).2.2,(mem_filter.mp hj).2.1]
  rw [locus,locus,← sub_div,div_le_iff₀ (by positivity)] at h
  rw [le_div_iff₀ hn]
  linarith only [h]

theorem window_mass (g : Draw m n) (good : ¬crowded s g)
    (hmn : m < n) (x : Fin n) {l r : ℕ} (hl : l < r) (hr : r ≤ n) :
    window (placed g) x l r ≤ 1 + quota s m n l r + 2*s := by
  let t : Fin n := ⟨l,by omega⟩
  let u : Fin n := ⟨r-1,by omega⟩
  let A := (shortSide s x (g x) t).filter fun j => t.val ≤ (placed g j x).val
  let B := (longSide s x (g x) u).filter fun j => (placed g j x).val ≤ u.val
  let C := central s x (g x) l r
  have ha : A.card < s := lt_of_not_ge (fun h => good ⟨x,t,Or.inl h⟩)
  have hb : B.card < s := lt_of_not_ge (fun h => good ⟨x,u,Or.inr h⟩)
  have hc : (C.card:ℚ) ≤ 1 + quota s m n l r := central_mass _ _ _ hmn hl.le
  let S := univ.filter fun j => l ≤ (placed g j x).val ∧ (placed g j x).val < r
  have hh : S ⊆ C ∪ (A ∪ B) := by
    intro j hj
    obtain ⟨hi,ho⟩ := (mem_filter.mp hj).2
    by_cases h : locus x (g x) j + 640*s ≤ t.val
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl
        (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hi⟩))))
    by_cases h' : (u.val:ℚ) + 640*s ≤ locus x (g x) j
    · have he : (placed g j x).val ≤ u.val := by change _ ≤ r-1; omega
      exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr
        (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h'⟩,he⟩))))
    have he : (u.val:ℚ) ≤ r := by exact_mod_cast (show u.val ≤ r from Nat.sub_le _ _)
    exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,le_of_not_ge h,
      (le_of_not_ge h').trans (add_le_add he le_rfl)⟩))
  have hcount := (card_le_card hh).trans ((card_union_le C (A ∪ B)).trans
      (Nat.add_le_add_left (card_union_le A B) _))
  have hq : (S.card:ℚ) ≤ C.card + 2*(s:ℚ) := by
    exact_mod_cast (show S.card ≤ C.card + 2*s by omega)
  rw [window,sum_boole]
  exact hq.trans (add_le_add hc le_rfl)

end LatinGrid
