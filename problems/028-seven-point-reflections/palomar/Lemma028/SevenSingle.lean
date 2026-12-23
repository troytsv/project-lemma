module

public import Lemma028.SevenBase
public import Lemma028.Reflection019

@[expose] public section

namespace Seven
open Finset Reflection019

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem six_models (i : Fin 4) :
    ∀ w ∈ reflections (extremalShape i),
      (∀ c ∈ extremalShape i, w-c ∈ reflections (extremalShape i)) →
      ∃ a ∈ extremalShape i, ∃ b ∈ extremalShape i, w=a+b := by
  fin_cases i <;> decide +kernel

private theorem obstruction {A : Finset ℤ} (h : Bad A) {z : ℤ} (hz : z ∈ A)
    (eq : score (A.erase z)=26)
    (survives : ∀ b ∈ A.erase z, 2*z-b ∈ reflections (A.erase z)) : False := by
  let B := A.erase z
  have n : B.card=6 := by rw [show B=A.erase z by rfl,card_erase_of_mem hz,h.n]
  have sub : B ⊆ A := erase_subset _ _
  have ap : ProgressionFree B :=
    fun _ hx _ hy _ hu => h.ap _ (sub hx) _ (sub hy) _ (sub hu)
  obtain ⟨i,t,d,hd,model⟩ := (six_reflection_equality B n ap).mp eq
  let C := extremalShape i
  have mem (c : ℤ) (hc : c ∈ C) : affine t d c ∈ B := by
    rw [model]
    exact mem_image_of_mem _ hc
  have cov (c : ℤ) (hc : c ∈ C) : ∃ w ∈ reflections C, d*(w+c)=2*(z-t) := by
    have he : 2*z-affine t d c ∈ reflections B := survives _ (mem c hc)
    rw [model,reflections_image_affine] at he
    obtain ⟨w,hw,ew⟩ := mem_image.mp he
    refine ⟨w,hw,?_⟩
    unfold affine at ew
    linear_combination ew
  obtain ⟨w,hw,ew⟩ := cov 0 (extremalShape_zero i)
  have all (c : ℤ) (hc : c ∈ C) : w-c ∈ reflections C := by
    obtain ⟨y,hy,ey⟩ := cov c hc
    have he := mul_left_cancel₀ hd (ew.trans ey.symm)
    rwa [show w-c=y by omega]
  obtain ⟨a,ha,b,hb,s⟩ := six_models i w hw all
  have mid : affine t d a + affine t d b = 2*z := by
    rw [s] at ew
    unfold affine
    linear_combination ew
  have e := h.ap _ (sub (mem _ ha)) _ hz _ (sub (mem _ hb)) mid
  exact (mem_erase.mp (mem _ ha)).1 e

/-- A singleton parity class loses all seven values in its target column.
At the lowest possible score every remaining outgoing value would survive.
The six-point classification rules that out. -/
theorem single {A : Finset ℤ} (h : Bad A) {z : ℤ} (hz : z ∈ A)
    (lonely : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, 2*a-z=2*b-c → c=z) : False := by
  let W := A.image (fun a => 2*a-z)
  let B := A.erase z
  have count : W.card=7 := (card_image_of_injective _ (by
    intro a b e
    change 2*a-z=2*b-z at e
    omega)).trans h.n
  have dis : Disjoint W (reflections B) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,c,hc,eq⟩ := mem_reflections.mp hy
    exact (mem_erase.mp hc).1 (lonely _ ha _ (mem_of_mem_erase hb) _ (mem_of_mem_erase hc) eq.symm)
  have sub : W ∪ reflections B ⊆ reflections A := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact mem_reflections.mpr ⟨a,ha,z,hz,rfl⟩
    · obtain ⟨a,ha,b,hb,rfl⟩ := mem_reflections.mp hx
      exact mem_reflections.mpr ⟨a,mem_of_mem_erase ha,b,mem_of_mem_erase hb,rfl⟩
  have cnt : (W ∪ reflections B).card = 7+score B := by
    rw [card_union_of_disjoint dis,count,score]
  have le : score B+7 ≤ score A := by
    rw [add_comm,← cnt]
    exact card_le_card sub
  have low := h.issue.resolve_right (fun no => no ⟨z,hz,le⟩)
  have b6 : B.card=6 := by rw [show B=A.erase z by rfl,card_erase_of_mem hz,h.n]
  have floor : 26 ≤ score B := six_reflection_lower B b6 fun _ ha _ hb _ hc =>
    h.ap _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb) _ (mem_of_mem_erase hc)
  have same : W ∪ reflections B = reflections A := by
    apply eq_of_subset_of_card_le sub
    rw [cnt]
    change score A ≤ _
    omega
  apply obstruction h hz (by change score B=26; omega)
  intro b hb
  have col : 2*z-b ∈ W ∪ reflections B :=
    same.symm ▸ mem_reflections.mpr ⟨_,hz,_,mem_of_mem_erase hb,rfl⟩
  apply (mem_union.mp col).resolve_left
  intro bad
  obtain ⟨a,ha,e⟩ := mem_image.mp bad
  exact (mem_erase.mp hb).1 (lonely _ ha _ hz _ (mem_of_mem_erase hb) e)

end Seven
