import Transfer
import Reflection019

namespace Transfer019
open Finset Prime019
variable {p : ℕ} [Fact p.Prime]

theorem reduce_free {M : Finset ℤ} {w : ℤ} (hp : 3*w < p) (h : Width M w)
    (hf : Modular019.ProgressionFree M) : ProgressionFree (reduce p M) := by
  intro a ha b hb c hc he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  have hr : 2*y-z ∈ Modular019.reflections M := Modular019.mem_reflections.mpr ⟨y,hy,z,hz,rfl⟩
  have hq : x ∈ Modular019.reflections M := Modular019.mem_reflections.mpr ⟨x,hx,x,hx,by ring⟩
  have eq : x = 2*y-z := cast_inj hp (reflected_width h) hq hr (by
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    linear_combination he)
  exact congrArg (fun k : ℤ => (k : ZMod p)) (hf x hx y hy z hz (by omega))

def model (p : ℕ) (i : Fin 4) := reduce p (Reflection019.extremalShape i)

theorem model_spec (hp : 36 < p) (i : Fin 4) :
    (model p i).card = 6 ∧ ProgressionFree (model p i) ∧ (reflections (model p i)).card = 26 := by
  have h : Width (Reflection019.extremalShape i) 12 := by
    unfold Width
    fin_cases i <;> decide +kernel
  obtain ⟨hc,hf,hs⟩ := Reflection019.extremalShape_spec i
  have hlt : (3 : ℤ)*12 < p := by omega
  refine ⟨?_,reduce_free hlt h hf,(score_no_wrap hlt h).trans hs⟩
  exact (card_image_of_injOn (cast_inj (by omega : (12 : ℤ) < p) h)).trans hc

theorem of_model (hp : 36 < p) {A : Finset (ZMod p)} {i : Fin 4}
    (ha : HasAffineShape A (model p i)) :
    A.card = 6 ∧ ProgressionFree A ∧ (reflections A).card = 26 := by
  obtain ⟨hc,hf,hs⟩ := model_spec hp i
  obtain ⟨he,hfree,hscore⟩ := shape_data ha hf
  exact ⟨he.trans hc,hfree,hscore.trans hs⟩

theorem descend {A : Finset (ZMod p)} {M : Finset ℤ}
    (hc : A.card = 6) (hf : ProgressionFree A)
    (hm : M.card = 6) (hfree : Modular019.ProgressionFree M)
    (ha : HasAffineShape A (reduce p M)) (hs : (Modular019.reflections M).card ≤ 26) :
    ∃ i : Fin 4, HasAffineShape A (model p i) := by
  have eq := (Reflection019.six_reflection_lower M hm hfree).antisymm hs
  obtain ⟨i,t,d,_,he⟩ := (Reflection019.six_reflection_equality M hm hfree).mp eq.symm
  have him : reduce p M = (model p i).image (affine (t : ZMod p) (d : ZMod p)) := by
    rw [he]
    simp [model,reduce,image_image,Function.comp_def,Reflection019.affine,affine]
  have hd : (d : ZMod p) ≠ 0 := by
    intro hz
    have hcard := (shape_data (shape_symm ha) hf).1.trans hc
    have hsub : reduce p M ⊆ {(t : ZMod p)} := by
      rw [him,hz]
      intro x hx
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      simp [affine]
    have := card_le_card hsub
    rw [hcard,card_singleton] at this
    omega
  exact ⟨i,shape_trans ha ⟨t,d,hd,him⟩⟩

theorem large_sound (hp : 216 < p) {A : Finset (ZMod p)} (hc : A.card = 6)
    (hf : ProgressionFree A) (hs : (reflections A).card ≤ 26) :
    ∃ i : Fin 4, HasAffineShape A (model p i) := by
  obtain ⟨M,hm,_,hfree,ha,he⟩ := six_no_wrap hp hc hf hs
  exact descend hc hf hm hfree ha (he.le.trans hs)

theorem large_exact (hp : 216 < p) (A : Finset (ZMod p)) (hc : A.card = 6)
    (hf : ProgressionFree A) :
    26 ≤ (reflections A).card ∧
    ((reflections A).card = 26 ↔ ∃ i : Fin 4, HasAffineShape A (model p i)) := by
  have hwin : (∃ i : Fin 4, HasAffineShape A (model p i)) → (reflections A).card = 26 :=
    fun ⟨_,h⟩ => (of_model (by omega) h).2.2
  refine ⟨?_,fun e => large_sound hp hc hf e.le,hwin⟩
  by_contra! h
  exact h.ne (hwin (large_sound hp hc hf h.le))

#print axioms model_spec
#print axioms of_model
#print axioms large_exact
end Transfer019
