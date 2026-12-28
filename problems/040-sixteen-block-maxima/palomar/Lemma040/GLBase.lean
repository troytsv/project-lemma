module

public import Lemma040.C16Fours

@[expose] public section

namespace Capacity16.Grid
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400

abbrev Mask := Finset Nat
abbrev Family := Finset Mask

def grid7 : Family :=
  {{0,1,2,3}, {0,4,5,6}, {1,4,7,8}, {2,5,7,9},
   {3,6,7,10}, {0,8,9,10}, {0,7,11,12}}
def center : Mask := {0,7,11,12}
def spokes : Family := grid7.erase center
def hubs : Mask := {0,7}
def ends : Mask := {11,12}
def cells : Mask := {1,2,3,4,5,6,8,9,10}
def tags : Mask := {13,14,15}
def link : Mask := {0,7,13,14,15}
def rows : Family := {{1,2,3},{4,5,6},{8,9,10}}
def cols : Family := {{1,4,8},{2,5,9},{3,6,10}}
def core (S : Mask) := S ∩ center
def cell (S : Mask) := S ∩ cells
def tag (S : Mask) := S ∩ tags

/-- Rank-one core, one tag, three cells. -/
def Trip (S : Mask) : Prop :=
  (core S).card = 1 ∧ (cell S).card = 3 ∧ (tag S).card = 1

variable {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}

theorem cen : center ∈ grid7 := by decide

theorem grid_in (g : Weighted.fours A = grid7) : grid7 ⊆ A := by
  rw [← g]
  exact filter_subset _ _

theorem sp_in (g : Weighted.fours A = grid7) : spokes ⊆ A :=
  Subset.trans (erase_subset _ _) (grid_in g)

theorem sp_four {S : Mask} (hs : S ∈ spokes) : S.card = 4 :=
  (show ∀ F ∈ spokes, F.card = 4 by decide) S hs

theorem sp_card : spokes.card = 6 := by decide

theorem four_cases (g : Weighted.fours A = grid7) {S : Mask} (hs : S ∈ A) (sz : S.card = 4) :
    S = center ∨ S ∈ spokes := by
  have mem : S ∈ Weighted.fours A := mem_filter.mpr ⟨hs,sz⟩
  rw [g] at mem
  by_cases e : S = center
  · exact Or.inl e
  exact Or.inr (mem_erase.mpr ⟨e,mem⟩)

theorem part {S : Mask} (sub : S ⊆ range 16) :
    core S ∪ cell S ∪ tag S = S := by
  unfold core cell tag
  rw [← inter_union_distrib_left, ← inter_union_distrib_left,
      show center ∪ cells ∪ tags = range 16 by decide, inter_eq_left.mpr sub]

theorem split_card (S U V : Mask) (sep : Disjoint U V) :
    (S ∩ (U ∪ V)).card = (S ∩ U).card + (S ∩ V).card := by
  rw [inter_union_distrib_left,card_union_of_disjoint]
  exact sep.mono (inter_subset_right) (inter_subset_right)

theorem parts {S : Mask} (sub : S ⊆ range 16) :
    S.card = (core S).card + (cell S).card + (tag S).card := by
  calc
    _ = (S ∩ ((center ∪ cells) ∪ tags)).card := by
      rw [show center ∪ cells ∪ tags = range 16 by decide,inter_eq_left.mpr sub]
    _ = _ := by
      rw [split_card _ _ _ (by decide),split_card _ _ _ (by decide)]
      rfl

theorem core_card (S : Mask) :
    (core S).card = (S ∩ hubs).card + (S ∩ ends).card := by
  unfold core
  rw [show center = hubs ∪ ends by decide,split_card _ _ _ (by decide)]

theorem meet_strip (h : Weighted k v A w) (g : Weighted.fours A = grid7)
    {S : Mask} (hs : S ∈ A) (i : Nat) (L : Mask) (abs : i ∉ S)
    (hl : insert i L ∈ grid7) : (S ∩ L).Nonempty := by
  obtain ⟨x,hx⟩ := h.meet S hs _ (grid_in g hl)
  obtain ⟨xs,xl⟩ := mem_inter.mp hx
  exact ⟨x,mem_inter.mpr ⟨xs,(mem_insert.mp xl).resolve_left (by rintro rfl; exact abs xs)⟩⟩

theorem hit_rows (h : Weighted k v A w) (g : Weighted.fours A = grid7)
    {S : Mask} (hs : S ∈ A) (abs : 0 ∉ S) : ∀ L ∈ rows, (S ∩ L).Nonempty :=
  fun L hl => meet_strip h g hs 0 L abs ((show ∀ R ∈ rows, insert 0 R ∈ grid7 by decide) L hl)

theorem hit_cols (h : Weighted k v A w) (g : Weighted.fours A = grid7)
    {S : Mask} (hs : S ∈ A) (abs : 7 ∉ S) : ∀ L ∈ cols, (S ∩ L).Nonempty :=
  fun L hl => meet_strip h g hs 7 L abs ((show ∀ R ∈ cols, insert 7 R ∈ grid7 by decide) L hl)

theorem three_hits (S X Y Z : Mask) (a : Disjoint X Y) (b : Disjoint (X ∪ Y) Z)
    (u : X ∪ Y ∪ Z = cells)
    (p : (S ∩ X).Nonempty) (q : (S ∩ Y).Nonempty) (r : (S ∩ Z).Nonempty) :
    3 ≤ (cell S).card := by
  rw [cell,← u,split_card _ _ _ b,split_card _ _ _ a]
  have := card_pos.mpr p
  have := card_pos.mpr q
  have := card_pos.mpr r
  omega

theorem few_hubs (h : Weighted k v A w) (g : Weighted.fours A = grid7)
    {S : Mask} (hs : S ∈ A) (few : (S ∩ hubs).card < 2) : 3 ≤ (cell S).card := by
  by_cases x : 0 ∈ S
  · have y : 7 ∉ S := by
      intro y
      have both : hubs ⊆ S := by
        intro i hi
        simp only [hubs,mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact x
        · exact y
      rw [inter_eq_right.mpr both,show hubs.card = 2 by decide] at few
      exact Nat.lt_irrefl _ few
    have p := hit_cols h g hs y
    exact three_hits S {1,4,8} {2,5,9} {3,6,10} (by decide) (by decide) (by decide)
      (p _ (by decide)) (p _ (by decide)) (p _ (by decide))
  have p := hit_rows h g hs x
  exact three_hits S {1,2,3} {4,5,6} {8,9,10} (by decide) (by decide) (by decide)
    (p _ (by decide)) (p _ (by decide)) (p _ (by decide))

theorem link_of_counts (h : Weighted k v A w) (g : Weighted.fours A = grid7)
    {S : Mask} (hs : S ∈ A) (few : (cell S).card = 0) (all : (tag S).card = 3)
    (sz : S.card = 5) : S = link := by
  have hu : 2 ≤ (S ∩ hubs).card := by
    by_contra bad
    replace bad := Nat.lt_of_not_ge bad
    have := few_hubs h g hs bad
    omega
  have sh := eq_of_subset_of_card_le (show S ∩ hubs ⊆ hubs from inter_subset_right)
    (by rw [show hubs.card = 2 by decide]; exact hu)
  have st := eq_of_subset_of_card_le (show S ∩ tags ⊆ tags from inter_subset_right)
    (by rw [show tags.card = 3 by decide]; exact all.ge)
  have inc : link ⊆ S := by
    rw [show link = hubs ∪ tags by decide]
    exact union_subset (inter_eq_right.mp sh) (inter_eq_right.mp st)
  exact (eq_of_subset_of_card_le inc (by rw [sz]; decide)).symm

end Capacity16.Grid
