import PencilSplitIndex
import PencilDistinct
import PencilAllHigh
import PencilCode

namespace CoverForty.PencilRows
open Finset Incidence PencilSpare

theorem no_split {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    {slots : Fin 4 × Bool ↪ Point} (r : Rays B slots) (d4 : (ElevenCore.doubledTypes B).card = 4)
    (P : CenterEndpoints B slots)
    (split : SplitSpare (centers B slots) (exterior B) (B 13) (B 14) P.leftExterior P.rightExterior) : False := by
  classical
  obtain ⟨g,inj,cent,early,late⟩ := split_index split
  let a (t : Fin 4 × Bool) : ↥(centers B slots) × Bool := (⟨g t.1,cent t.1⟩,t.2)
  have rawinj : Function.Injective a := by
    intro t u same
    exact Prod.ext (inj (congrArg (fun v : ↥(centers B slots) × Bool => v.1.val) same))
      (congrArg (fun v : ↥(centers B slots) × Bool => v.2) same)
  let E : Fin 4 × Bool ↪ Block := ⟨_,petal_inj.comp ((split_endpoints_injective cov full r split).comp rawinj)⟩
  have hitLow (x : Point) (hx : x ∈ outsideLow B) (i : Fin 4) : ∃ b, E (i,b) ∈ row B x := by
    rcases split_outside_low_matches_one cov full r split (cent i) hx with ⟨h,_⟩ | ⟨h,_⟩
    · exact ⟨false,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp h).1⟩⟩
    · exact ⟨true,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp h).1⟩⟩
  obtain ⟨W,eight,rep⟩ := realize_center_codes full cov r d4 E hitLow
  let X := exterior B
  let S := B 13 ∩ X
  let T := B 14 ∩ X
  have earlyTight (i : Fin 4) (h : i.val < 2) := split.leftExterior (g i) (mem_inter.mpr ⟨early i h,cent i⟩)
  have lateTight (i : Fin 4) (h : 2 ≤ i.val) := split.rightExterior (g i) (mem_inter.mpr ⟨late i h,cent i⟩)
  have loads (i : Fin 4) (b : Bool) : (B (E (i,b)) ∩ X).card = 9 := by
    cases b
    · exact (split_exterior_loads cov full split (cent i)).1
    · exact (split_exterior_loads cov full split (cent i)).2
  have cap (V : Finset Point) (sub : V ⊆ X) (i : Fin 4) (b : Bool) :
      (V ∩ B (E (i,b))).card ≤ 9 := by
    have inside : V ∩ B (E (i,b)) ⊆ B (E (i,b)) ∩ X := fun _ hz =>
      mem_inter.mpr ⟨(mem_inter.mp hz).2,sub (mem_inter.mp hz).1⟩
    exact (card_le_card inside).trans (loads i b).le
  apply no_center_codes cov E W eight rep S T (earlyTight 0 (by decide)).spareCard.ge
    (lateTight 2 (by decide)).spareCard.ge (cap S inter_subset_right 2) (cap T inter_subset_right 0)
  · intro z hz i hi b hb
    have t := earlyTight i hi
    cases b
    · exact disjoint_left.mp t.leftDisjoint (mem_inter.mpr ⟨hb,(mem_inter.mp hz).2⟩) hz
    · exact disjoint_left.mp t.rightDisjoint (mem_inter.mpr ⟨hb,(mem_inter.mp hz).2⟩) hz
  · intro z hz i hi b hb
    have t := lateTight i hi
    cases b
    · exact disjoint_left.mp t.leftDisjoint (mem_inter.mpr ⟨hb,(mem_inter.mp hz).2⟩) hz
    · exact disjoint_left.mp t.rightDisjoint (mem_inter.mpr ⟨hb,(mem_inter.mp hz).2⟩) hz
  · intro z hz i both
    have outside : z ∈ X := (mem_union.mp hz).elim (fun h => (mem_inter.mp h).2) (fun h => (mem_inter.mp h).2)
    have h1 : z ∈ P.leftExterior (g i) := mem_inter.mpr ⟨both.1,outside⟩
    have h2 : z ∈ P.rightExterior (g i) := mem_inter.mpr ⟨both.2,outside⟩
    by_cases hi : i.val < 2
    · exact disjoint_left.mp (earlyTight i hi).petalsDisjoint h1 h2
    · exact disjoint_left.mp (lateTight i (by omega)).petalsDisjoint h1 h2

/-- Four doubled rays on one center cannot occur in a full physical cover.
The four-type upper bound makes the repeated-type condition automatic. -/
theorem no_pencil {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    {slots : Fin 4 × Bool ↪ Point} (r : Rays B slots)
    (d4 : (ElevenCore.doubledTypes B).card = 4) : False := by
  let P := centerEndpoints full cov r
  rcases physical_spare_dichotomy full cov r P with both | split
  · exact no_all_high full cov r d4 both
  · exact no_split full cov r d4 P split

#print axioms no_pencil
end CoverForty.PencilRows
