module

public import Dihedral014.Cycle014

@[expose] public section

namespace Span014
open Finset
variable {n : ℕ} [NeZero n] {A B : Finset (ZMod n)}

def Mixed (A B : Finset (ZMod n)) := ∀ z, ∃ x ∈ A, ∃ y ∈ B, x + y = z
def Same (A B : Finset (ZMod n)) := ∀ z,
  (∃ x ∈ A, ∃ y ∈ A, x-y=z) ∨ (∃ x ∈ B, ∃ y ∈ B, x-y=z)

/-- Restrict the mixed sum to a collection of centers in one short arc. -/
theorem local_capacity {m k base : ℕ} (X : Finset (ZMod n)) (sub : X ⊆ B)
    (interval : ∀ a ∈ A, ZMod.val a < m) (mix : Mixed A B)
    (bounded : ∀ x ∈ X, ∃ d : ℕ, d ≤ k ∧ x = (base : ZMod n) + d) :
    n ≤ k+m + A.card*(B.card-X.card) := by
  classical
  let I := (range (k+m)).image (fun d : ℕ => (base : ZMod n) + d)
  let rest := (A ×ˢ (B \ X)).image (fun z => z.1 + z.2)
  have hs : (univ : Finset (ZMod n)) ⊆ I ∪ rest := by
    intro z _
    obtain ⟨a,ha,b,hb,rfl⟩ := mix z
    by_cases hx : b ∈ X
    · obtain ⟨d,hd,rfl⟩ := bounded b hx
      apply mem_union_left
      apply mem_image.mpr
      refine ⟨a.val+d,mem_range.mpr (by have := interval a ha; omega), ?_⟩
      simp [add_left_comm, add_comm]
    · exact mem_union_right _ (mem_image.mpr
        ⟨(a,b), mem_product.mpr ⟨ha, mem_sdiff.mpr ⟨hb,hx⟩⟩, rfl⟩)
  have hh := card_le_card hs
  have hi : I.card ≤ k+m := (card_image_le).trans_eq (card_range _)
  have hr : rest.card ≤ A.card*(B.card-X.card) := by
    refine (card_image_le).trans_eq ?_
    rw [card_product,card_sdiff_of_subset sub]
  have hu := card_union_le I rest
  simpa only [card_univ, ZMod.card] using (hh.trans (hu.trans (Nat.add_le_add hi hr)))

theorem max_gap {m : ℕ} (c : Cycle n B) (interval : ∀ a ∈ A, ZMod.val a < m)
    (mix : Mixed A B) (i : ℕ) : c.point (i+1) ≤ c.point i + m := by
  obtain ⟨a,ha,b,hb,h⟩ := mix ((c.point i+m : ℕ) : ZMod n)
  have hlt := interval a ha
  let y := c.point i+m-a.val
  have hy : (y : ZMod n) = b := by
    dsimp [y]
    rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]
    exact sub_eq_iff_eq_add.mpr (by rw [←h,add_comm])
  obtain ⟨j,hj⟩ := c.complete y (hy ▸ hb)
  have ij : i < j := c.increasing.lt_iff_lt.mp (by dsimp [y] at hj; omega)
  have s := c.increasing.monotone (show i+1 ≤ j by omega)
  dsimp [y] at hj
  omega

omit [NeZero n] in
private theorem cast_inj_arc {base k x y : ℕ} (hk : k < n)
    (h0 : base ≤ x) (h1 : x ≤ base+k) (h2 : base ≤ y) (h3 : y ≤ base+k)
    (eqc : (x : ZMod n) = y) : x=y := by
  have hval : ((x-base : ℕ) : ZMod n) = ((y-base : ℕ) : ZMod n) := by
    simp only [Nat.cast_sub h0, Nat.cast_sub h2, eqc]
  have h := congrArg ZMod.val hval
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h
  omega

theorem four_centers {m k i : ℕ} (c : Cycle n B) (hk : k < n)
    (ends : c.point (i+3) ≤ c.point i+k) (interval : ∀ a ∈ A, ZMod.val a < m)
    (mix : Mixed A B) : n ≤ k+m + A.card*(B.card-4) := by
  let f (j : Fin 4) : ZMod n := c.point (i+j.val)
  let X := univ.image f
  have inj : Function.Injective f := by
    intro j l hj
    have bj := j.isLt
    have bl := l.isLt
    have e := cast_inj_arc hk (c.increasing.monotone (Nat.le_add_right i j.val))
      ((c.increasing.monotone (show i+j.val ≤ i+3 by omega)).trans ends)
      (c.increasing.monotone (Nat.le_add_right i l.val))
      ((c.increasing.monotone (show i+l.val ≤ i+3 by omega)).trans ends) hj
    apply Fin.ext
    exact Nat.add_left_cancel (c.increasing.injective e)
  have xc : X.card = 4 := by simp [X,card_image_of_injective _ inj]
  have sub : X ⊆ B := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact c.member _
  have cap := local_capacity (n:=n) (base:=c.point i) (k:=k) X sub interval mix (by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    have bj := j.isLt
    have hl := c.increasing.monotone (Nat.le_add_right i j.val)
    have hu := (c.increasing.monotone (show i+j.val ≤ i+3 by omega)).trans ends
    refine ⟨c.point (i+j.val)-c.point i,by omega, ?_⟩
    dsimp [f]
    rw [Nat.cast_sub hl]
    abel)
  rwa [xc] at cap

end Span014
