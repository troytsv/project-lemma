module

public import Deletion019.Codes

@[expose] public section

namespace Score27Pilot.E
open Finset Modular019
variable {K : Type} [Field K] [DecidableEq K] {x y : K}

def kept (v : ℕ) : Finset ℕ :=
  (range 36).filter (fun i => i/6 ≠ v ∧ i%6 ≠ v ∧ i ≠ 10 ∧ i ≠ 24)

def short : Finset ℕ := ((kept 5).erase 26).erase 18

theorem sizes : (kept 5).card = 23 ∧ (kept 1).card = 24 ∧ short.card = 21 := by
  decide +kernel

theorem Saturated.erased_iff (H : Saturated x y) {v i : ℕ} (hv : v<6) (hi : i<6)
    (hne : i ≠ v) : point x y i ∈ (shape x y).erase (point x y v) :=
  mem_erase.mpr ⟨fun he => hne (H.inj hi hv he), point_mem hi⟩

theorem Saturated.more (H : Saturated x y) (v : ℕ) (hv : v=5 ∨ v=1) :
    ∃ i ∈ kept v, ∃ j ∈ kept v, i<j ∧ val x y i = val x y j := by
  have hlt : v<6 := by omega
  have map : Set.MapsTo (val x y) (kept v)
      (reflections ((shape x y).erase (point x y v))) := by
    intro i hi
    obtain ⟨hr,ha,hb,_⟩ := mem_filter.mp hi
    have hm := mem_range.mp hr
    exact mem_reflections.mpr
      ⟨_,H.erased_iff hlt (by omega) ha,_,H.erased_iff hlt (by omega) hb,rfl⟩
  have bound : (reflections ((shape x y).erase (point x y v))).card < (kept v).card := by
    have he := (Score27.physical_equality _ H.card H.free H.small H.heavy).2 _
      (point_mem (x:=x) (y:=y) hlt)
    change (reflections ((shape x y).erase (point x y v))).card = 22 at he
    rw [he]
    rcases hv with rfl|rfl
    · rw [sizes.1]; decide
    · rw [sizes.2.1]; decide
  obtain ⟨i,hi,j,hj,hne,h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to bound map
  rcases lt_or_gt_of_ne hne with lt|gt
  · exact ⟨i,hi,j,hj,lt,h⟩
  · exact ⟨j,hj,i,hi,gt,h.symm⟩

theorem Saturated.use_coverage (H : Saturated x y) (v : ℕ) (hv : v=5 ∨ v=1)
    (lines : List W) (h : allRows v lines = true) :
    ∃ i j, val x y i = val x y j ∧
      (lines.any (same (row i j)) = true ∨ bad (row i j) = true) := by
  obtain ⟨i,hi,j,hj,hlt,he⟩ := H.more v hv
  obtain ⟨hri,hi₁,hi₂,_,_⟩ := mem_filter.mp hi
  obtain ⟨hrj,hj₁,hj₂,hj₃,hj₄⟩ := mem_filter.mp hj
  have lti := mem_range.mp hri
  have ltj := mem_range.mp hrj
  have hdis := (H.collision lti ltj hlt.ne he).1
  have hom : omits v i j = true := by simp [omits,hi₁.symm,hi₂.symm,hj₁.symm,hj₂.symm]
  have hc := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr lti)) j
    (List.mem_range.mpr ltj)
  simp only [covered,hlt,decide_true,hdis,hom,Bool.true_and,Bool.not_true,
     Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
  exact ⟨i,j,he,by tauto⟩

private theorem retained (x y : K) (h₃ : val x y 1 = val x y 26)
    (h₄ : val x y 13 = val x y 18) (i : ℕ) (hi : i<36) (ha : i/6 ≠ 5) (hb : i%6 ≠ 5) :
    val x y i ∈ short.image (val x y) := by
  by_cases h : i=10
  · subst i; exact mem_image.mpr ⟨3,by decide,forced₁ x y⟩
  by_cases k : i=24
  · subst i; exact mem_image.mpr ⟨20,by decide,forced₂ x y⟩
  by_cases l : i=26
  · subst i; exact mem_image.mpr ⟨1,by decide,h₃⟩
  by_cases m : i=18
  · subst i; exact mem_image.mpr ⟨13,by decide,h₄⟩
  exact mem_image_of_mem _ (mem_erase.mpr ⟨m,mem_erase.mpr ⟨l,mem_filter.mpr
    ⟨mem_range.mpr hi,ha,hb,h,k⟩⟩⟩)

theorem Saturated.no_four (H : Saturated x y) (h₃ : val x y 1 = val x y 26)
    (h₄ : val x y 13 = val x y 18) : False := by
  have sub : reflections ((shape x y).erase (point x y 5)) ⊆ short.image (val x y) := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_reflections.mp hz
    obtain ⟨ha',ha⟩ := mem_erase.mp ha
    obtain ⟨hb',hb⟩ := mem_erase.mp hb
    rw [← image_points] at ha hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have li := mem_range.mp hi
    have lj := mem_range.mp hj
    have eq : (6*i+j)/6=i := by omega
    have rem : (6*i+j)%6=j := by omega
    have hv := retained x y h₃ h₄ (6*i+j) (by omega)
      (by rw [eq]; exact fun h => ha' (congrArg _ h))
      (by rw [rem]; exact fun h => hb' (congrArg _ h))
    change 2*point x y ((6*i+j)/6) - point x y ((6*i+j)%6) ∈ _ at hv
    rwa [eq,rem] at hv
  have hle : 22 ≤ short.card :=
    (H.heavy _ (point_mem (by decide : 5<6))).trans ((card_le_card sub).trans card_image_le)
  rw [sizes.2.2] at hle
  omega

#print axioms Saturated.use_coverage
#print axioms Saturated.no_four
end Score27Pilot.E
