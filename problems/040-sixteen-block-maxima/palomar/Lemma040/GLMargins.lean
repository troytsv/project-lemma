module

public import Lemma040.GLStrips

@[expose] public section

namespace Capacity16.Grid
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400

variable {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}

/-- A fixed core or tag can use only the available capacity of its single label. -/
theorem part_le {R : Mask} {T : Family} (w : Mask → Nat) {X : Mask} {i : Nat}
    (hi : i ∈ X ∩ R) : (∑ Y ∈ T.filter (fun Y => Y ∩ R = X ∩ R), w Y) ≤
      Weighted.load T w i := by
  apply sum_le_sum_of_subset
  intro Y hy
  obtain ⟨yt,ey⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨yt,(mem_inter.mp (ey.symm ▸ hi : i ∈ Y ∩ R)).1⟩

theorem Tight.margins (d : Tight k v A w) (eq : 4*v = 13*k + 4*a k v)
    (hp : 0 < hHub k v) : View (rest A) w (mCell k v) (hHub k v) := by
  obtain ⟨me,li,ce,he,lim⟩ := d.stats eq
  have h : ∀ i ∈ hubs, Weighted.load (rest A) w i = hHub k v := by
    intro i hi
    have := d.hub_load i hi
    omega
  refine ⟨by omega,hp,lim,fun X x => d.wt.pos X (rest_sub A x),fun _ x => d.trip x,
    d.agree,?_,?_,?_,h,?_,d.transversal,d.proper⟩
  · intro X x
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_one.trans_le (d.trip x).1.ge)
    have b := part_le (T := rest A) w hi
    have inc : i ∈ hubs ∪ ends := by
      rw [show hubs ∪ ends = center by decide]
      exact (mem_inter.mp hi).2
    unfold core
    rcases mem_union.mp inc with p | p
    · have := h i p
      omega
    have := d.end_load i p
    omega
  · intro X x
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_one.trans_le (d.trip x).2.2.ge)
    exact le_trans (part_le w hi) (d.tag_eq i (mem_inter.mp hi).2).le
  · intro i hi
    have e : crossing (rest A) i = tower (rest A) i := by
      ext X
      simp only [crossing,tower,cell,mem_filter,mem_inter,hi,and_true]
    rw [e]
    exact d.cell_eq i hi
  · intro i hi R hr
    exact (d.balanced i hi R hr).trans (h i hi)

/-- A zero remainder forces the exact integral dimensions. -/
theorem Tight.multiple (d : Tight k v A w) (eq : 4*v = 13*k + 4*a k v)
    (zero : hHub k v = 0) : ∃ s : Nat, k = 16*s ∧ v = 55*s := by
  obtain ⟨_,_,_,he,_⟩ := d.stats eq
  refine ⟨k / 16, ?_⟩
  omega

end Capacity16.Grid
