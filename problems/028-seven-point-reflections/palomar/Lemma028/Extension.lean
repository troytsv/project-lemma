module

public import Lemma028.ReflectionCore

@[expose] public section

namespace Reflection019.Extension

open Finset

abbrev Law := ℤ × ℤ

def evaluate (z : ℚ) (p : Law) : ℚ := p.1 + p.2 * z

def input (b : List ℤ) : List Law := (0,1) :: b.map (fun x => (x,0))

def reflectLaw (p q : Law) : Law := (2*p.1-q.1, 2*p.2-q.2)

def laws (b : List ℤ) : List Law :=
  ((input b).flatMap fun p => (input b).map (reflectLaw p)).eraseDups

def lineSet (b : List ℤ) (z : ℚ) : Finset ℚ := insert z (asRational b.toFinset)

private theorem input_value {b : List ℤ} {p : Law} (h : p ∈ input b) (z : ℚ) :
    evaluate z p ∈ lineSet b z := by
  simp only [input, List.mem_cons, List.mem_map] at h
  rcases h with rfl|⟨a,ha,rfl⟩
  · simp [lineSet,evaluate]
  · apply Finset.mem_insert_of_mem
    simpa [evaluate,asRational] using
      mem_image_of_mem (fun x : ℤ => (x:ℚ)) (List.mem_toFinset.mpr ha)

private theorem input_slope {b : List ℤ} {p : Law} (h : p ∈ input b) :
    p.2=0 ∨ p.2=1 := by
  simp only [input, List.mem_cons, List.mem_map] at h
  rcases h with rfl|⟨x,_,rfl⟩ <;> simp

theorem law_value {b : List ℤ} {p : Law} (h : p ∈ laws b) (z : ℚ) :
    evaluate z p ∈ reflections (lineSet b z) := by
  simp only [laws, List.mem_eraseDups, List.mem_flatMap, List.mem_map] at h
  obtain ⟨a,ha,c,hc,rfl⟩ := h
  refine mem_reflections.mpr ⟨_,input_value ha z,_,input_value hc z,?_⟩
  dsimp [evaluate,reflectLaw]
  push_cast
  ring

theorem law_slope {b : List ℤ} {p : Law} (h : p ∈ laws b) :
    -1 ≤ p.2 ∧ p.2 ≤ 2 := by
  simp only [laws, List.mem_eraseDups, List.mem_flatMap, List.mem_map] at h
  obtain ⟨a,ha,c,hc,rfl⟩ := h
  have := input_slope ha
  have := input_slope hc
  dsimp [reflectLaw]
  omega

/-- Six times the intersection parameter of two affine laws of unequal slope. -/
def crossing (p q : Law) : ℤ := (q.1-p.1)*(6/(p.2-q.2))

def candidates (l : List Law) : List ℤ :=
  (l.flatMap fun p => (l.filter (fun q => p.2 ≠ q.2)).map (crossing p)).eraseDups

theorem cross_eq {p q : Law} {z : ℚ} (hp : -1 ≤ p.2 ∧ p.2 ≤ 2)
    (hq : -1 ≤ q.2 ∧ q.2 ≤ 2) (hne : p ≠ q) (he : evaluate z p=evaluate z q) :
    p.2≠q.2 ∧ (crossing p q:ℚ)=6*z := by
  have hd : p.2≠q.2 := by
    intro h
    apply hne
    apply Prod.ext _ h
    unfold evaluate at he
    rw [h] at he
    exact_mod_cast (add_right_cancel he)
  have mulDiv : (p.2-q.2)*(6/(p.2-q.2))=6 := by
    have h : p.2-q.2 = -3 ∨ p.2-q.2 = -2 ∨ p.2-q.2 = -1 ∨
        p.2-q.2 = 1 ∨ p.2-q.2 = 2 ∨ p.2-q.2 = 3 := by omega
    rcases h with h|h|h|h|h|h <;> rw [h] <;> decide
  have ident : (↑(p.2-q.2) : ℚ)*z = ↑(q.1-p.1) := by
    unfold evaluate at he
    push_cast
    linear_combination he
  refine ⟨hd,?_⟩
  have H : (↑(p.2-q.2) : ℚ) * ↑(6/(p.2-q.2)) = (6:ℚ) := by exact_mod_cast mulDiv
  rw [crossing, Int.cast_mul, ← ident]
  linear_combination z*H

theorem coverage {b : List ℤ} (z : ℚ) (hn : 26 < (laws b).toFinset.card)
    (hs : (reflections (lineSet b z)).card ≤ 26) :
    ∃ t ∈ candidates (laws b), (t:ℚ)=6*z := by
  let l := (laws b).toFinset
  have sub : l.image (evaluate z) ⊆ reflections (lineSet b z) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact law_value (List.mem_toFinset.mp hp) z
  have small := Finset.card_le_card sub
  have notInj := Finset.not_injOn_of_card_image_lt
    (show (l.image (evaluate z)).card < l.card by exact lt_of_le_of_lt (small.trans hs) hn)
  unfold Set.InjOn at notInj
  push Not at notInj
  obtain ⟨p,hp,q,hq,he,hne⟩ := notInj
  have hp' : p∈laws b := List.mem_toFinset.mp hp
  have hq' : q∈laws b := List.mem_toFinset.mp hq
  obtain ⟨hd, hqz⟩ := cross_eq (law_slope hp') (law_slope hq') hne he
  refine ⟨crossing p q,?_,hqz⟩
  simp only [candidates,List.mem_eraseDups,List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq]
  exact ⟨p,hp',q,⟨hq',hd⟩,rfl⟩

def sample (b : List ℤ) (t : ℤ) : List ℤ := t :: b.map (6*·)

theorem sample_image {b : List ℤ} {t : ℤ} {z : ℚ} (h : (t:ℚ)=6*z) :
    asRational (sample b t).toFinset = (lineSet b z).image (affine 0 6) := by
  simp only [sample, List.toFinset_cons, lineSet, asRational, Finset.image_insert,
    affine, zero_add, h, Finset.image_image]
  congr 1
  ext x
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by simp [affine]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨6*a, ⟨a, ha, rfl⟩, by simp [affine]⟩

end Reflection019.Extension
