module

public import Lemma028.ReflectionCore

@[expose] public section

/-! The physical problem and its behavior under signed affine changes. -/
namespace Seven
open Finset Reflection019

def score (A : Finset ℤ) := (reflections A).card
def P : Finset ℤ := {0,1,3,4,9,10,12}
def Q : Finset ℤ := {0,1,3,7,9,10,12}

def Drop (A : Finset ℤ) : Prop := ∃ i ∈ A, score (A.erase i) + 7 ≤ score A

structure Bad (A : Finset ℤ) : Prop where
  n : A.card = 7
  ap : ProgressionFree A
  hi : score A ≤ 36
  notP : ¬HasAffineShape A P
  issue : (score A ≤ 33 ∧ ¬HasAffineShape A Q) ∨ ¬Drop A

def Colour (A E : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    2*a-c = 2*b-d → (c ∈ E ↔ d ∈ E)

def Pressure (A : Finset ℤ) : Prop :=
  ∃ E ⊆ A, Colour A E ∧
    E.card.choose 2 + (A.card-E.card).choose 2 + 3 + score A < A.card*A.card

variable {A B : Finset ℤ} {t d : ℤ}

theorem score_image (B : Finset ℤ) (t : ℤ) (hd : d ≠ 0) :
    score (B.image (affine t d)) = score B :=
  card_reflections_image_affine B t hd

theorem score_erase (B : Finset ℤ) (t : ℤ) (hd : d ≠ 0) (i : ℤ) :
    score ((B.image (affine t d)).erase (affine t d i)) = score (B.erase i) := by
  rw [← image_erase (affine_injective t hd), score_image _ _ hd]

theorem drop_image (A : Finset ℤ) (t : ℤ) (hd : d ≠ 0) :
    Drop (A.image (affine t d)) ↔ Drop A := by
  constructor
  · rintro ⟨i,hi,h⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [score_erase _ _ hd,score_image _ _ hd] at h
    exact ⟨x,hx,h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨_,mem_image_of_mem _ hi,by rwa [score_erase _ _ hd,score_image _ _ hd]⟩

/-- Two adjacent labels in the model guarantee an integral step on pulling back. -/
theorem descendShape (hb : 0 ∈ B) (ho : 1 ∈ B) (hd : d ≠ 0)
    (h : HasAffineShape (A.image (affine t d)) B) : HasAffineShape A B := by
  obtain ⟨r,m,hm,he⟩ := h
  have ex (z : ℤ) (hz : z ∈ B) : ∃ x ∈ A, affine t d x = affine r m z :=
    mem_image.mp (he.symm ▸ mem_image_of_mem _ hz)
  obtain ⟨x,_,hx⟩ := ex _ hb
  obtain ⟨y,_,hy⟩ := ex _ ho
  simp only [affine,mul_zero,add_zero,mul_one] at hx hy
  have eq : m = d*(y-x) := by rw [mul_sub]; omega
  have ne : y-x ≠ 0 := right_ne_zero_of_mul (eq ▸ hm : d*(y-x) ≠ 0)
  refine ⟨x,y-x,ne,?_⟩
  apply Finset.image_injective (affine_injective t hd)
  rw [he,image_image]
  apply image_congr
  intro i _
  simp only [Function.comp_apply,affine,eq,← hx]
  ring

theorem Bad.scale (h : Bad A) (t : ℤ) (hd : d ≠ 0) : Bad (A.image (affine t d)) := by
  refine ⟨(card_image_of_injective _ (affine_injective t hd)).trans h.n,
    (progressionFree_image_affine_iff _ _ hd).mpr h.ap, (score_image A t hd).trans_le h.hi,
    fun hh => h.notP (descendShape (by decide) (by decide) hd hh),?_⟩
  rcases h.issue with ⟨hs,hn⟩|hn
  · exact Or.inl ⟨(score_image A t hd).trans_le hs,
      fun hh => hn (descendShape (by decide) (by decide) hd hh)⟩
  · exact Or.inr (mt (drop_image A t hd).mp hn)

theorem Pressure.scale (h : Pressure A) (t : ℤ) (hd : d ≠ 0) :
    Pressure (A.image (affine t d)) := by
  obtain ⟨E,sub,col,cap⟩ := h
  have fi := affine_injective t hd
  refine ⟨E.image (affine t d),image_mono _ sub,?_,by
    rwa [card_image_of_injective _ fi,card_image_of_injective _ fi,score_image A t hd]⟩
  intro a ha b hb c hc e he h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  rw [affine_reflection,affine_reflection] at h
  have mem (x : ℤ) : affine t d x ∈ E.image (affine t d) ↔ x ∈ E := by
    rw [mem_image]
    simp only [fi.eq_iff,exists_eq_right]
  rw [mem,mem]
  exact col _ hx _ hy _ hu _ hv (fi h)

end Seven
