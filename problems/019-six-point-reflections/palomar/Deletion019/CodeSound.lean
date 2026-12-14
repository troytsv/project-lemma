module

public import Deletion019.SharedAffine
public import Deletion019.CheckedRows
public import Deletion019.RowSound

@[expose] public section

namespace SharedD
open Finset Modular019 Score27 Score27Path
open Score27Pilot.E (W evalK disjoint omits same same_zero const_nonzero)
variable {K : Type} [Field K]
def reflect (T : List W) (i : ℕ) : W :=
  let a := T[i/6]?.getD (0,0,0)
  let b := T[i%6]?.getD (0,0,0)
  (2*a.1-b.1,2*a.2.1-b.2.1,2*a.2.2-b.2.2)

def row (T : List W) (i j : ℕ) : W :=
  let a := reflect T i
  let b := reflect T j
  (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)

def point (T : List W) (x y : K) (i : ℕ) := evalK K (T[i]?.getD (0,0,0)) x y
def val (T : List W) (x y : K) (i : ℕ) := 2*point T x y (i/6) - point T x y (i%6)
def pair (T : List W) (x y : K) (i : ℕ) := (point T x y (i/6), point T x y (i%6))

theorem row_zero (T : List W) (x y : K) (i j : ℕ) :
    evalK K (row T i j) x y = 0 ↔ val T x y i = val T x y j := by
  have key : evalK K (row T i j) x y = val T x y i - val T x y j := by
    simp only [row,reflect,evalK,val,point,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    ring
  rw [key,sub_eq_zero]

variable [DecidableEq K]

structure Sat (T : List W) (x y : K) : Prop where
  card : (chart K T x y).card = 6
  free : ProgressionFree (chart K T x y)
  small : (reflections (chart K T x y)).card ≤ 27
  heavy : ∀ z ∈ chart K T x y, 22 ≤ (reflections ((chart K T x y).erase z)).card

theorem image_points (T : List W) (x y : K) : (range 6).image (point T x y) = chart K T x y := rfl

variable {T : List W} {x y : K}

theorem point_mem {i : ℕ} (h : i < 6) : point T x y i ∈ chart K T x y := by
  rw [← image_points]
  exact mem_image_of_mem _ (mem_range.mpr h)

theorem Sat.inj (H : Sat T x y) {i j : ℕ} (hi : i<6) (hj : j<6)
    (he : point T x y i = point T x y j) : i=j := by
  have h : Set.InjOn (point T x y) (↑(range 6) : Set ℕ) := card_image_iff.mp (by
    rw [image_points T x y,H.card,card_range])
  exact h (mem_range.mpr hi) (mem_range.mpr hj) he

theorem Sat.pair_inj (H : Sat T x y) {i j : ℕ} (hi : i<36) (hj : j<36)
    (he : pair T x y i = pair T x y j) : i=j := by
  have h1 : i/6 = j/6 := H.inj (by omega) (by omega) (congrArg Prod.fst he)
  have h2 : i%6 = j%6 := H.inj (by omega) (by omega) (congrArg Prod.snd he)
  omega

theorem Sat.no_diag (H : Sat T x y) {i j : ℕ} (hi : i<36) (hj : j<36)
    (hne : i ≠ j) (he : val T x y i = val T x y j) : i/6 ≠ i%6 := by
  intro h
  unfold val at he
  rw [h] at he
  have hz : point T x y (i%6) = point T x y (j/6) := by
    exact H.free _ (point_mem (by omega)) _ (point_mem (by omega)) _ (point_mem
      (show j%6<6 by omega)) (by linear_combination he)
  have h2 : point T x y (i%6) = point T x y (j%6) := by linear_combination 2*hz - he
  exact hne (H.pair_inj hi hj (Prod.ext (by simpa only [pair,h] using hz) h2))

theorem Sat.in_fiber (H : Sat T x y) {i : ℕ} (hi : i<36)
    (hne : i/6 ≠ i%6) {z : K} (he : val T x y i = z) :
    pair T x y i ∈ fiber (chart K T x y) z := by
  refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨point_mem (by omega),point_mem (by omega),?_⟩,he⟩
  exact fun h => hne (H.inj (by omega) (by omega) h)

theorem Sat.collision (H : Sat T x y) {i j : ℕ} (hi : i<36) (hj : j<36)
    (hne : i ≠ j) (he : val T x y i = val T x y j) :
    disjoint i j = true ∧ fiber (chart K T x y) (val T x y i) = {pair T x y i,pair T x y j} := by
  have h₁ := H.no_diag hi hj hne he
  have h₂ := H.no_diag hj hi hne.symm he.symm
  have ha := H.in_fiber hi h₁ rfl
  have hb := H.in_fiber hj h₂ he.symm
  have hne' : pair T x y i ≠ pair T x y j := fun h => hne (H.pair_inj hi hj h)
  have hz : val T x y i ∈ offReflections (chart K T x y) :=
    mem_image.mpr ⟨_,(mem_filter.mp ha).1,rfl⟩
  rcases fiber_structure H.card H.free H.small H.heavy hz with hs | ⟨hs,hd⟩
  · exact (hne' (card_le_one.mp hs.le _ ha _ hb)).elim
  have d := hd _ ha _ hb hne'
  have no (a b : ℕ) (u : a=i/6 ∨ a=i%6) (v : b=j/6 ∨ b=j%6) : a ≠ b := by
    rintro rfl
    have hl : point T x y a ∈ ({(pair T x y i).1,(pair T x y i).2} : Finset K) := by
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


theorem Sat.no_third (H : Sat T x y) {i j k : ℕ} (hi : i<36) (hj : j<36) (hk : k<36)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (e : val T x y i = val T x y j) (f : val T x y i = val T x y k) : False := by
  have hd := (H.collision hi hj ij e).2
  have hh := H.in_fiber hk (H.no_diag hk hi ik.symm f.symm) f.symm
  rw [hd,mem_insert,mem_singleton] at hh
  rcases hh with h|h
  · exact ik (H.pair_inj hi hk h.symm)
  · exact jk (H.pair_inj hj hk h.symm)

#print axioms Sat.collision
#print axioms Sat.no_third
end SharedD
