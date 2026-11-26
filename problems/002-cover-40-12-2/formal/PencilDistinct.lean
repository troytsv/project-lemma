import PencilSparePhysical
import PencilPopulation

namespace CoverForty.PencilSpare

open Finset Incidence PencilRows

variable {B : Blocks} {slots : Fin 4 × Bool ↪ Point}

theorem tight_at_center {E : CenterEndpoints B slots}
    (split : SplitSpare (centers B slots) (exterior B) (B 13) (B 14)
      E.leftExterior E.rightExterior) {x : Point} (hx : x ∈ centers B slots)
    (hsp : x ∈ B 13 ∨ x ∈ B 14) :
    ∃ s : Block, (s = 13 ∨ s = 14) ∧ x ∈ B s ∧
      TightExterior (exterior B) (E.leftExterior x) (E.rightExterior x) (B s ∩ exterior B) := by
  rcases hsp with hl | hr
  · exact ⟨13, Or.inl rfl, hl, split.leftExterior x (mem_inter.mpr ⟨hl,hx⟩)⟩
  · exact ⟨14, Or.inr rfl, hr, split.rightExterior x (mem_inter.mpr ⟨hr,hx⟩)⟩

theorem split_exterior_loads {E : CenterEndpoints B slots}
    (cov : L14.CoversPairs B) (full : ∀ i, (B i).card = 12)
    (split : SplitSpare (centers B slots) (exterior B) (B 13) (B 14)
      E.leftExterior E.rightExterior) {x : Point} (hx : x ∈ centers B slots) :
    (E.leftExterior x).card = 9 ∧ (E.rightExterior x).card = 9 := by
  obtain ⟨_,_,_,ht⟩ := tight_at_center split hx (mem_union.mp (E.mem_spares full cov hx))
  exact ⟨ht.leftCard,ht.rightCard⟩

theorem unique_center_at_petal (full : ∀ i, (B i).card = 12) (r : Rays B slots)
    (j : Fin 4) (a : Fin 3) (hload : (B (petal j a) ∩ exterior B).card = 9)
    {x y : Point} (hx : x ∈ centers B slots) (hy : y ∈ centers B slots)
    (hxm : x ∈ B (petal j a)) (hym : y ∈ B (petal j a)) : x = y := by
  by_contra hxy
  let T : Finset Point := {x,y,slots (j,false),slots (j,true)}
  have sep (b : Bool) : x ≠ slots (j,b) ∧ y ≠ slots (j,b) := by
    exact ⟨fun e => (mem_sdiff.mp hx).2 (mem_map.mpr ⟨(j,b),mem_univ _,e.symm⟩),
      fun e => (mem_sdiff.mp hy).2 (mem_map.mpr ⟨(j,b),mem_univ _,e.symm⟩)⟩
  have hf : slots (j,false) ≠ slots (j,true) := fun h =>
    Bool.false_ne_true (congrArg Prod.snd (slots.injective h))
  have ht : T.card = 4 := by
    simp [T, hxy, (sep false).1,(sep false).2,(sep true).1,(sep true).2,hf]
  have copy_zero (b : Bool) : slots (j,b) ∈ B 0 :=
    copies_in_center r (mem_map.mpr ⟨(j,b), mem_univ _, rfl⟩)
  have copy_petal (b : Bool) : slots (j,b) ∈ B (petal j a) := by
    apply (mem_filter.mp (show petal j a ∈ row B (slots (j,b)) from ?_)).2
    rw [r,ray]
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  have hwithin (S : Finset Point) (a₁ : x ∈ S) (a₂ : y ∈ S)
      (a₃ : slots (j,false) ∈ S) (a₄ : slots (j,true) ∈ S) : T ⊆ S := by
    intro z hz
    simp only [T,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hs := hwithin _ hxm hym (copy_petal false) (copy_petal true)
  have hi := hwithin _ (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 (copy_zero false) (copy_zero true)
  have hd : Disjoint T (B (petal j a) ∩ exterior B) :=
    disjoint_left.mpr fun _ ht' he => (mem_sdiff.mp (mem_inter.mp he).2).2 (hi ht')
  have hc : (T ∪ (B (petal j a) ∩ exterior B)).card ≤ (B (petal j a)).card :=
    card_le_card (union_subset hs inter_subset_left)
  rw [card_union_of_disjoint hd,ht,hload,full] at hc
  omega

theorem split_endpoints_injective {E : CenterEndpoints B slots}
    (cov : L14.CoversPairs B) (full : ∀ i, (B i).card = 12) (r : Rays B slots)
    (split : SplitSpare (centers B slots) (exterior B) (B 13) (B 14)
      E.leftExterior E.rightExterior) :
    Function.Injective (fun t : ↥(centers B slots) × Bool =>
      if t.2 then E.right t.1 else E.left t.1) := by
  let F (t : ↥(centers B slots) × Bool) := if t.2 then E.right t.1 else E.left t.1
  have mem (t : ↥(centers B slots) × Bool) :
      t.1.val ∈ B (petal (F t).1 (F t).2) := by
    obtain ⟨x,b⟩ := t
    cases b
    · exact (mem_filter.mp (E.leftMem x x.property)).2
    · exact (mem_filter.mp (E.rightMem x x.property)).2
  have load (t : ↥(centers B slots) × Bool) :
      (B (petal (F t).1 (F t).2) ∩ exterior B).card = 9 := by
    obtain ⟨x,b⟩ := t
    have hs := split_exterior_loads cov full split x.property
    cases b
    · exact hs.1
    · exact hs.2
  intro u v h
  change F u = F v at h
  have hu : u.1 = v.1 := Subtype.ext
    (unique_center_at_petal full r _ _ (load u) u.1.property v.1.property (mem u)
      (h.symm ▸ mem v))
  obtain ⟨x,b⟩ := u
  obtain ⟨y,c⟩ := v
  change x = y at hu
  subst y
  cases b <;> cases c
  · rfl
  · exact (E.distinct x x.property h).elim
  · exact (E.distinct x x.property h.symm).elim
  · rfl

theorem split_low_matches_one {E : CenterEndpoints B slots}
    (cov : L14.CoversPairs B) (full : ∀ i, (B i).card = 12)
    (split : SplitSpare (centers B slots) (exterior B) (B 13) (B 14)
      E.leftExterior E.rightExterior) {x y : Point} (hx : x ∈ centers B slots)
    (hy : y ∈ exterior B) (hl : y ∉ B 13) (hr : y ∉ B 14) :
    (y ∈ E.leftExterior x ∧ y ∉ E.rightExterior x) ∨
      (y ∈ E.rightExterior x ∧ y ∉ E.leftExterior x) := by
  obtain ⟨s, hs, _, ht⟩ := tight_at_center split hx (mem_union.mp (E.mem_spares full cov hx))
  have hnot : y ∉ B s := by rcases hs with rfl | rfl <;> assumption
  rw [← ht.partition,mem_union,mem_union] at hy
  have pair := hy.resolve_right fun h => hnot (mem_inter.mp h).1
  rcases pair with hp | hq
  · exact Or.inl ⟨hp,fun hq => disjoint_left.mp ht.petalsDisjoint hp hq⟩
  · exact Or.inr ⟨hq,fun hp => disjoint_left.mp ht.petalsDisjoint hp hq⟩


theorem split_outside_low_matches_one {E : CenterEndpoints B slots}
    (cov : L14.CoversPairs B) (full : ∀ i, (B i).card = 12) (r : Rays B slots)
    (split : SplitSpare (centers B slots) (exterior B) (B 13) (B 14)
      E.leftExterior E.rightExterior) {x y : Point} (hx : x ∈ centers B slots)
    (hy : y ∈ outsideLow B) :
    (y ∈ E.leftExterior x ∧ y ∉ E.rightExterior x) ∨
      (y ∈ E.rightExterior x ∧ y ∉ E.leftExterior x) := by
  rw [exterior_low_iff full cov r] at hy
  obtain ⟨he, hn⟩ := mem_sdiff.mp hy
  exact split_low_matches_one cov full split hx he
    (fun hm => hn (mem_union_left _ hm)) (fun hm => hn (mem_union_right _ hm))

end CoverForty.PencilSpare
