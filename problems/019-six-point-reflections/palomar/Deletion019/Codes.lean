module

public import Deletion019.RootDeletion

@[expose] public section

namespace Score27Pilot.E
open Finset Modular019 Score27
variable {K : Type} [Field K]

def point (x y : K) (i : ℕ) := evalK K (pts[i]?.getD (0,0,0)) x y
def val (x y : K) (i : ℕ) := 2*point x y (i/6) - point x y (i%6)
def pair (x y : K) (i : ℕ) := (point x y (i/6), point x y (i%6))

theorem row_zero (x y : K) (i j : ℕ) :
    evalK K (row i j) x y = 0 ↔ val x y i = val x y j := by
  have key : evalK K (row i j) x y = val x y i - val x y j := by
    simp only [row,reflect,evalK,val,point,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    ring
  rw [key,sub_eq_zero]

theorem forced₁ (x y : K) : val x y 3 = val x y 10 := by
  rw [← row_zero,covers.2.1]
  simp [evalK]

theorem forced₂ (x y : K) : val x y 20 = val x y 24 := by
  rw [← row_zero,covers.2.2.1]
  simp [evalK]

variable [DecidableEq K]

def shape (x y : K) : Finset K := {0,1,-4,x,x+2,y}

structure Saturated (x y : K) : Prop where
  card : (shape x y).card = 6
  free : ProgressionFree (shape x y)
  small : (reflections (shape x y)).card ≤ 27
  heavy : ∀ z ∈ shape x y, 22 ≤ (reflections ((shape x y).erase z)).card

theorem image_points (x y : K) : (range 6).image (point x y) = shape x y := by
  rw [show range 6 = ({0,1,2,3,4,5} : Finset ℕ) from by decide]
  norm_num [image_insert,point,pts,evalK,shape]

variable {x y : K}

theorem point_mem {i : ℕ} (h : i < 6) : point x y i ∈ shape x y := by
  rw [← image_points]
  exact mem_image_of_mem _ (mem_range.mpr h)

theorem Saturated.inj (H : Saturated x y) {i j : ℕ} (hi : i<6) (hj : j<6)
    (he : point x y i = point x y j) : i=j := by
  have h : Set.InjOn (point x y) (↑(range 6) : Set ℕ) := card_image_iff.mp (by
    rw [image_points,H.card,card_range])
  exact h (mem_range.mpr hi) (mem_range.mpr hj) he

theorem Saturated.pair_inj (H : Saturated x y) {i j : ℕ} (hi : i<36) (hj : j<36)
    (he : pair x y i = pair x y j) : i=j := by
  have h1 : i/6 = j/6 := H.inj (by omega) (by omega) (congrArg Prod.fst he)
  have h2 : i%6 = j%6 := H.inj (by omega) (by omega) (congrArg Prod.snd he)
  omega

theorem Saturated.no_diag (H : Saturated x y) {i j : ℕ} (hi : i<36) (hj : j<36)
    (hne : i ≠ j) (he : val x y i = val x y j) : i/6 ≠ i%6 := by
  intro h
  unfold val at he
  rw [h] at he
  have hz : point x y (i%6) = point x y (j/6) := by
    exact H.free _ (point_mem (by omega)) _ (point_mem (by omega)) _ (point_mem
      (show j%6<6 by omega)) (by linear_combination he)
  have h2 : point x y (i%6) = point x y (j%6) := by linear_combination 2*hz - he
  exact hne (H.pair_inj hi hj (Prod.ext (by simpa only [pair,h] using hz) h2))

theorem Saturated.in_fiber (H : Saturated x y) {i : ℕ} (hi : i<36)
    (hne : i/6 ≠ i%6) {z : K} (he : val x y i = z) :
    pair x y i ∈ fiber (shape x y) z := by
  refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨point_mem (by omega),point_mem (by omega),?_⟩,he⟩
  exact fun h => hne (H.inj (by omega) (by omega) h)

theorem Saturated.collision (H : Saturated x y) {i j : ℕ} (hi : i<36) (hj : j<36)
    (hne : i ≠ j) (he : val x y i = val x y j) :
    disjoint i j = true ∧ fiber (shape x y) (val x y i) = {pair x y i,pair x y j} := by
  have h₁ := H.no_diag hi hj hne he
  have h₂ := H.no_diag hj hi hne.symm he.symm
  have ha := H.in_fiber hi h₁ rfl
  have hb := H.in_fiber hj h₂ he.symm
  have hne' : pair x y i ≠ pair x y j := fun h => hne (H.pair_inj hi hj h)
  have hz : val x y i ∈ offReflections (shape x y) :=
    mem_image.mpr ⟨_,(mem_filter.mp ha).1,rfl⟩
  rcases fiber_structure H.card H.free H.small H.heavy hz with hs | ⟨hs,hd⟩
  · exact (hne' (card_le_one.mp hs.le _ ha _ hb)).elim
  have d := hd _ ha _ hb hne'
  have no (a b : ℕ) (u : a=i/6 ∨ a=i%6) (v : b=j/6 ∨ b=j%6) : a ≠ b := by
    rintro rfl
    have hl : point x y a ∈ ({(pair x y i).1,(pair x y i).2} : Finset K) := by
      rcases u with rfl|rfl <;> simp [pair]
    apply disjoint_left.mp d hl
    rcases v with rfl|rfl <;> simp [pair]
  constructor
  · simp only [disjoint,Bool.and_eq_true,bne_iff_ne]
    exact ⟨⟨⟨⟨⟨h₁,no _ _ (.inl rfl) (.inl rfl)⟩,no _ _ (.inl rfl) (.inr rfl)⟩,
      no _ _ (.inr rfl) (.inl rfl)⟩, no _ _ (.inr rfl) (.inr rfl)⟩,h₂⟩
  · symm
    apply eq_of_subset_of_card_le
    · exact insert_subset ha (singleton_subset_iff.mpr hb)
    · rw [hs,card_pair hne']

#print axioms Saturated.collision
end Score27Pilot.E
