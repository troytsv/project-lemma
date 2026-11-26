import TwentySampleScarcity

namespace CoverForty.TwentySample
open Finset Incidence SmallCore

/-- Classes covering the pool need not be disjoint. Each class permits at most
one selected element because distinct selected elements are compatible. -/
theorem card_le_color_count {α κ : Type*} [DecidableEq α]
    (G pool : Finset α) (colors : Finset κ) (colorClass : κ → Finset α)
    (compatible : α → α → Prop) (sub : G ⊆ pool)
    (cover : pool ⊆ colors.biUnion colorClass)
    (pairwise : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → compatible x y)
    (conflict : ∀ k ∈ colors, ∀ x ∈ colorClass k, ∀ y ∈ colorClass k, x ≠ y → ¬ compatible x y) :
    G.card ≤ colors.card := by
  have fits : G ⊆ colors.biUnion (fun k => G ∩ colorClass k) := by
    intro x hx
    obtain ⟨k,hk,hxk⟩ := mem_biUnion.mp (cover (sub hx))
    exact mem_biUnion.mpr ⟨k,hk,mem_inter.mpr ⟨hx,hxk⟩⟩
  have one (k : κ) (hk : k ∈ colors) : (G ∩ colorClass k).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨gx,cx⟩ := mem_inter.mp hx
    obtain ⟨gy,cy⟩ := mem_inter.mp hy
    exact conflict k hk x cx y cy ne (pairwise x gx y gy ne)
  calc
    G.card ≤ (colors.biUnion (fun k => G ∩ colorClass k)).card := card_le_card fits
    _ ≤ ∑ k ∈ colors, (G ∩ colorClass k).card := card_biUnion_le
    _ ≤ ∑ _ ∈ colors, 1 := sum_le_sum one
    _ = colors.card := by simp

/-- Color the clean candidates and pay for every other selected row using a
residual axis budget. The compatibility predicate can include any necessary pair test. -/
theorem card_le_clean_colors_add_budget {κ : Type*} (base : Prefix)
    (G axes pool : Finset Mask) (colors : Finset κ) (colorClass : κ → Finset Mask)
    (compatible : Mask → Mask → Prop) (keep : axes ⊆ base.toFinset)
    (ok : PrefixGood (base + G.val))
    (screen : ∀ X ∈ G, (∀ a ∈ axes, rowExcess a X = 0) → X ∈ pool)
    (cover : pool ⊆ colors.biUnion colorClass)
    (pairwise : ∀ X ∈ G, ∀ Y ∈ G, X ≠ Y → compatible X Y)
    (conflict : ∀ k ∈ colors, ∀ X ∈ colorClass k, ∀ Y ∈ colorClass k,
      X ≠ Y → ¬ compatible X Y) :
    G.card ≤ colors.card + ∑ a ∈ axes, (8 - prefixCharge base a) := by
  let clean := G \ axes.biUnion (costly G)
  have sub : clean ⊆ pool := by
    intro X hX
    obtain ⟨inG,notCostly⟩ := mem_sdiff.mp hX
    apply screen X inG
    intro a ha
    by_contra ne
    exact notCostly (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨inG,Nat.pos_of_ne_zero ne⟩⟩)
  have bound := card_le_color_count clean pool colors colorClass compatible sub cover
    (fun X hX Y hY ne => pairwise X (mem_sdiff.mp hX).1 Y (mem_sdiff.mp hY).1 ne) conflict
  exact (count_clean base G axes keep ok).trans (Nat.add_le_add_right bound _)

/-- The common leaf rule takes the pairwise resource check directly. -/
theorem card_le_clean_resource_colors_add_budget {κ : Type*} (base : Prefix)
    (G axes pool : Finset Mask) (colors : Finset κ) (colorClass : κ → Finset Mask)
    (keep : axes ⊆ base.toFinset) (ok : PrefixGood (base + G.val))
    (screen : ∀ X ∈ G, (∀ a ∈ axes, rowExcess a X = 0) → X ∈ pool)
    (cover : pool ⊆ colors.biUnion colorClass)
    (conflict : ∀ k ∈ colors, ∀ X ∈ colorClass k, ∀ Y ∈ colorClass k,
      X ≠ Y → ¬ resourceFit (base + ({X,Y} : Finset Mask).val)) :
    G.card ≤ colors.card + ∑ a ∈ axes, (8 - prefixCharge base a) := by
  apply card_le_clean_colors_add_budget base G axes pool colors colorClass
    (fun X Y => resourceFit (base + ({X,Y} : Finset Mask).val)) keep ok screen cover _ conflict
  intro X hX Y hY _
  exact resourceFit_mono (resourceFit_of_good ok) (add_le_add_right
    (Finset.val_le_iff.mpr (insert_subset hX (singleton_subset_iff.mpr hY))) _)

section Check
open BranchPrice

private def checkSeed : Prefix := fixedPrefix 4 firstFour + {maskRow 338}
private def checkBin : Finset Mask := {maskRow 1416,maskRow 2145}
private def checkClasses : Finset (Finset Mask) := {checkBin,{maskRow 928}}

-- A real two-color fragment of the marked 338 branch.
example (G : Finset Mask)
    (sub : G ⊆ checkBin ∪ {maskRow 928})
    (pairs : ∀ X ∈ G, ∀ Y ∈ G, X ≠ Y → resourceFit (checkSeed + ({X,Y} : Finset Mask).val)) :
    G.card ≤ 2 := by
  refine (card_le_color_count G (checkBin ∪ {maskRow 928}) checkClasses id
    (fun X Y => resourceFit (checkSeed + ({X,Y} : Finset Mask).val))
    sub ?_ pairs ?_).trans (by decide +kernel)
  · intro X hX
    rcases mem_union.mp hX with h | h
    · exact mem_biUnion.mpr ⟨checkBin,mem_insert_self ..,h⟩
    · exact mem_biUnion.mpr ⟨{maskRow 928},mem_insert_of_mem (mem_singleton_self _),h⟩
  · intro c hc X hx Y hy ne good
    rcases mem_insert.mp hc with rfl | hc
    · simp only [id_eq,checkBin,mem_insert,mem_singleton] at hx hy
      have clashes :
          ¬ resourceFit (checkSeed + ({maskRow 1416,maskRow 2145} : Finset Mask).val) := by
        intro good
        have ha : maskRow 1416 ∈
            (checkSeed + ({maskRow 1416,maskRow 2145} : Finset Mask).val).toFinset := by decide +kernel
        have hb : maskRow 2145 ∈
            (checkSeed + ({maskRow 1416,maskRow 2145} : Finset Mask).val).toFinset := by decide +kernel
        have disjoint : maskRow 1416 ∩ maskRow 2145 = ∅ := by decide +kernel
        exact not_nonempty_empty (disjoint ▸ good.2.1 _ ha _ hb)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact ne rfl
      · exact clashes good
      · rw [Finset.pair_comm] at good
        exact clashes good
      · exact ne rfl
    · obtain rfl := mem_singleton.mp hc
      exact ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)

end Check

#print axioms card_le_clean_resource_colors_add_budget
end CoverForty.TwentySample
