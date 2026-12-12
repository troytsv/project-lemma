import CrossingLift
import CatalogueResult

namespace Transfer019
open Finset Prime019
variable {p : ℕ} [Fact p.Prime]

theorem cast_inj {M : Finset ℤ} {w : ℤ} (hp : w < p) (h : Width M w) :
    Set.InjOn (fun x : ℤ => (x : ZMod p)) (M : Set ℤ) := by
  intro a ha b hb he
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b p).mp he
  have hu := h a ha b hb
  have hl := h b hb a ha
  have hlt : (b-a).natAbs < (p : ℤ).natAbs := by omega
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt
  omega

theorem score_no_wrap {M : Finset ℤ} {w : ℤ} (hp : 3*w < p) (h : Width M w) :
    (reflections (reduce p M)).card = (Modular019.reflections M).card := by
  change (Modular019.reflections (M.image (fun z : ℤ => (z : ZMod p)))).card = _
  rw [NoWrap.reflections_image]
  exact card_image_of_injOn (cast_inj hp (reflected_width h))

theorem model_free {M : Finset ℤ} {w : ℤ} (hp : w < p) (h : Width M w)
    (hf : ProgressionFree (reduce p M)) : Modular019.ProgressionFree M := by
  intro a ha b hb c hc he
  have mem (x : ℤ) (hx : x ∈ M) : (x : ZMod p) ∈ reduce p M := mem_image_of_mem _ hx
  have hcast : (a : ZMod p) + (c : ZMod p) = 2 * (b : ZMod p) := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) he
  exact cast_inj hp h ha hb (hf _ (mem _ ha) _ (mem _ hb) _ (mem _ hc) hcast)

theorem shape_data {A B : Finset (ZMod p)} (h : HasAffineShape B A) (hf : ProgressionFree A) :
    B.card = A.card ∧ ProgressionFree B ∧ (reflections B).card = (reflections A).card := by
  obtain ⟨t,d,hd,rfl⟩ := h
  exact ⟨card_image_of_injective _ (affine_inj _ hd),free_image hd hf, by
    rw [reflections_image,card_image_of_injective _ (affine_inj _ hd)]⟩

/-- Normalize the deletion and carry its omitted point through the same map. -/
theorem normalize_six (hp : 81 < p) {A : Finset (ZMod p)} (hc : A.card = 6)
    (hf : ProgressionFree A) (hs : (reflections A).card ≤ 26) :
    ∃ b ∈ Reflection019.fiveCatalogue, ∃ z : ZMod p,
      HasAffineShape (insert z (reduce p b.toFinset)) A ∧
      z ∈ SixthCross.roots (reduce p b.toFinset) := by
  obtain ⟨x,hx,b,hb,hB⟩ := IntegerLift.six_catalogue hp A hc hf hs
  have inv := shape_symm (show HasAffineShape (A.erase x) (reduce p b.toFinset) from hB)
  obtain ⟨t,d,hd,he⟩ := inv
  have h5 := shape_data (show HasAffineShape (reduce p b.toFinset) (A.erase x) from ⟨t,d,hd,he⟩)
    (Modular019.progressionFree_mono (erase_subset x A) hf)
  have hn : HasAffineShape (insert (affine t d x) (reduce p b.toFinset)) A := by
    refine ⟨t,d,hd,?_⟩
    rw [he,← image_insert,insert_erase hx]
  refine ⟨b,hb,affine t d x,hn,SixthCross.catalogue_root hp _ _ ?_ h5.2.1 ?_ ?_⟩
  · rw [h5.1,card_erase_of_mem hx,hc]
  · have hlo := (IntegerLift.catalogue_iff hp (A.erase x)).mpr ⟨b,hb,hB⟩
    exact h5.2.2.le.trans hlo.2.2
  · exact (shape_data hn hf).2.2.le.trans hs

/-- This lifting step covers the entire catalogue regime, even before imposing no wrap. -/
theorem six_model (hp : 81 < p) {A : Finset (ZMod p)} (hc : A.card = 6)
    (hf : ProgressionFree A) (hs : (reflections A).card ≤ 26) :
    ∃ M : Finset ℤ, M.card = 6 ∧ Width M 72 ∧ Modular019.ProgressionFree M ∧
      HasAffineShape A (reduce p M) ∧ (reflections (reduce p M)).card = (reflections A).card := by
  obtain ⟨b,hb,z,hn,hroot⟩ := normalize_six hp hc hf hs
  have bounds := (Reflection019.fiveCatalogue_member_spec hb).2.2.2.2.2.2.2
  have hw : Width b.toFinset 24 := by
    intro x hx y hy
    exact sub_le_self _ (bounds y hy).1 |>.trans (bounds x hx).2
  obtain ⟨n,d,hd,_,_,he,hwidth⟩ := lift_root (by decide) hw hroot
  let M := insert n (b.toFinset.image fun x => d*x)
  have hsix : HasAffineShape (reduce p M) A := by
    refine shape_trans ?_ hn
    refine ⟨0,d,hd,?_⟩
    simp [reduce,M,image_image,Function.comp_def,affine,he]
  obtain ⟨hcard,hfree,hscore⟩ := shape_data hsix hf
  have hw72 : Width M 72 := hwidth
  have hlt : (72 : ℤ) < p := by omega
  refine ⟨M,?_,hw72,model_free hlt hw72 hfree,shape_symm hsix,hscore⟩
  have heq : (reduce p M).card = M.card := card_image_of_injOn (cast_inj hlt hw72)
  exact heq.symm.trans (hcard.trans hc)

theorem six_no_wrap (hp : 216 < p) {A : Finset (ZMod p)} (hc : A.card = 6)
    (hf : ProgressionFree A) (hs : (reflections A).card ≤ 26) :
    ∃ M : Finset ℤ, M.card = 6 ∧ Width M 72 ∧ Modular019.ProgressionFree M ∧
      HasAffineShape A (reduce p M) ∧ (Modular019.reflections M).card = (reflections A).card := by
  obtain ⟨M,hm,hw,hfM,ha,hsM⟩ := six_model (by omega) hc hf hs
  exact ⟨M,hm,hw,hfM,ha,(score_no_wrap (by omega) hw).symm.trans hsM⟩

#print axioms six_model
#print axioms six_no_wrap
end Transfer019
