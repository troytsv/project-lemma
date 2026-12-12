import Anchors
import SplitFive
import Together

open Finset

namespace PhysicalJoin

attribute [local irreducible] ChartProof.accepted Proof2.accepted

def Classified {p : ℕ} [Fact p.Prime] (C : Finset (ZMod p)) : Prop :=
  ∃ x y : ZMod p,
    (C = {0,1,3,x,y} ∧ (x,y) ∈ ChartProof.accepted p) ∨
    (C = {0,1,x,x+2,y} ∧ (x,y) ∈ Proof2.accepted p)

private theorem image_data {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} {t d : ZMod p}
    (hd : d ≠ 0) (hc : A.card = 5) (hf : Prime019.ProgressionFree A)
    (hs : (Prime019.reflections A).card ≤ 21) :
    let B := A.image (Prime019.affine t d)
    B.card = 5 ∧ Prime019.ProgressionFree B ∧ (Prime019.reflections B).card ≤ 21 := by
  dsimp only
  refine ⟨?_, Prime019.free_image hd hf, ?_⟩
  · rwa [Finset.card_image_of_injective _ (Prime019.affine_inj t hd)]
  · rwa [Prime019.reflections_image, Finset.card_image_of_injective _ (Prime019.affine_inj t hd)]

/-- An arbitrary qualifying five-set admits a field affine relabelling into a certified chart. -/
theorem five_normalized {p : ℕ} [Fact p.Prime] (hp : 27 < p) {B : Finset (ZMod p)}
    (hc : B.card = 5) (hf : Prime019.ProgressionFree B) (hs : (Prime019.reflections B).card ≤ 21) :
    ∃ t d : ZMod p, d ≠ 0 ∧ Classified (B.image (Prime019.affine t d)) := by
  obtain ⟨C,z,hC,h0,h1,hz,hz2,hne,hne',hCB⟩ := Anchors.normalized hc hf hs
  obtain ⟨x,y,h⟩ := SplitFive.cases_of_anchors hp hC h0 h1 hz hz2 hne hne'
  rcases h with h | h
  · obtain ⟨t,d,hd,he⟩ := Prime019.shape_trans h hCB
    have hdata := image_data (t:=t) hd hc hf hs
    change (B.image _).card = 5 ∧ _ at hdata
    rw [← he] at hdata
    have hsmall : ChartProof.Small x y := hdata
    have hacc := (BothCharts.normalized hp x y x y).1.mp hsmall
    exact ⟨t,d,hd,x,y,Or.inl ⟨he.symm,hacc⟩⟩
  · obtain ⟨t,d,hd,he⟩ := Prime019.shape_trans h hCB
    have hdata := image_data (t:=t) hd hc hf hs
    change (B.image _).card = 5 ∧ _ at hdata
    rw [← he] at hdata
    have hsmall : Proof2.Small x y := hdata
    have hacc := (BothCharts.normalized hp x y x y).2.mp hsmall
    exact ⟨t,d,hd,x,y,Or.inr ⟨he.symm,hacc⟩⟩

/-- Physical six-set deletion and certified chart, with the omitted point and inverse map. -/
theorem six_join {p : ℕ} [Fact p.Prime] (hp : 27 < p) (A : Finset (ZMod p)) (hc : A.card = 6)
    (hf : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+c=2*b → a=b)
    (hs : ((A ×ˢ A).image (fun q => 2*q.1-q.2)).card ≤ 26) :
    ∃ z ∈ A, ∃ t d : ZMod p, d ≠ 0 ∧
      (∀ w : ZMod p, (t+d*w-t)/d = w) ∧
      let f := fun w : ZMod p => t+d*w
      let C := (A.erase z).image f
      f z ∉ C ∧ A.image f = insert (f z) C ∧
      C.card = 5 ∧ (∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a+c=2*b → a=b) ∧
      ((C ×ˢ C).image (fun q => 2*q.1-q.2)).card ≤ 21 ∧
      (∃ x y : ZMod p, (C={0,1,3,x,y} ∧ (x,y) ∈ ChartProof.accepted p) ∨
                        (C={0,1,x,x+2,y} ∧ (x,y) ∈ Proof2.accepted p)) := by
  obtain ⟨z,hz,hsmall⟩ := Modular019.physical_deletion A hc hf hs
  have hfive : (A.erase z).card = 5 := by rw [card_erase_of_mem hz, hc]
  have hfree : Prime019.ProgressionFree (A.erase z) :=
    Modular019.progressionFree_mono (erase_subset z A) hf
  obtain ⟨t,d,hd,hclass⟩ := five_normalized hp hfive hfree hsmall
  have hinj := Prime019.affine_inj t hd
  have hdata := image_data (t:=t) hd hfive hfree hsmall
  refine ⟨z,hz,t,d,hd,fun w => (div_eq_iff hd).mpr (by ring), ?_, ?_,
    hdata.1,hdata.2.1,hdata.2.2,hclass⟩
  · rintro hm
    obtain ⟨w,hw,he⟩ := mem_image.mp hm
    exact (mem_erase.mp hw).1 (hinj he)
  · have h := image_insert (fun w : ZMod p => t+d*w) z (A.erase z)
    rwa [insert_erase hz] at h

#print axioms five_normalized
#print axioms six_join

end PhysicalJoin
