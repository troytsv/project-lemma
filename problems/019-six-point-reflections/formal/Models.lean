import Geometry
import LiftCore
import NoWrap
import Audit
import Audit2
import Join

namespace IntegerLift
open Finset ChartSolve
attribute [local irreducible] ChartProof.accepted Proof2.accepted ChartProof.rows Proof2.rows

def Short {p : ℕ} [Fact p.Prime] (M : Finset ℤ) (B : Finset (ZMod p)) : Prop :=
  M.card = 5 ∧ 0 ∈ M ∧ (∀ n ∈ M, 0 ≤ n ∧ n ≤ 27) ∧
    Prime019.HasAffineShape (M.image (fun n : ℤ => (n : ZMod p))) B

private theorem from_rows {p : ℕ} [Fact p.Prime] (hp : 27 < p) (P : Finset W) (r s : W)
    (x y : ZMod p) (hP : P.card = 5) (hC : (P.image (fun a => ev a x y)).card = 5)
    (h0 : (0,0,0) ∈ P) (h1 : (1,0,0) ∈ P) (hD : det r s ≠ 0)
    (hx : x = (numeratorX r s : ZMod p) / (det r s : ZMod p))
    (hy : y = (numeratorY r s : ZMod p) / (det r s : ZMod p))
    (hw : ∀ a ∈ P, ∀ b ∈ P, (Geo.height a r s - Geo.height b r s).natAbs ≤ 27) :
    ∃ M, Short M (P.image (fun a => ev a x y)) := by
  have hdet : (det r s).natAbs ≤ 27 := by simpa [Geo.height] using hw _ h1 _ h0
  obtain ⟨M,hM⟩ := LiftCore.lift P r s x y hP hC (det_cast_ne_zero hp hD hdet) hx hy hw
  exact ⟨M,hM⟩

private theorem first {p : ℕ} [Fact p.Prime] (hp : 27 < p) (x y : ZMod p)
    (h : (x,y) ∈ ChartProof.accepted p) : ∃ M, Short M (ChartPhys.physical x y) := by
  have hS := (ChartOne.exact_chart hp x y).mpr h
  obtain ⟨r,hr,s,hs,hD,hx,hy⟩ := ChartAudit.physical_cover hp x y _ rfl hS.1 hS.2.1 hS.2.2
  have hc : (ChartPhys.pts.image (fun a => ev a x y)).card = 5 := by rw [ChartPhys.pts_image]; exact hS.1
  have hm := from_rows hp ChartPhys.pts r s x y ChartPhys.pts_card hc (by decide) (by decide)
    hD hx hy (fun _ ha _ hb => Geo.one_bound hr hs ha hb)
  rwa [ChartPhys.pts_image] at hm

private theorem second {p : ℕ} [Fact p.Prime] (hp : 27 < p) (x y : ZMod p)
    (h : (x,y) ∈ Proof2.accepted p) : ∃ M, Short M (Phys2.physical x y) := by
  have h22 : 22 < p := by omega
  have hS := (ChartTwo.exact_chart h22 x y).mpr h
  obtain ⟨r,hr,s,hs,hD,hx,hy⟩ := ChartAuditTwo.physical_cover h22 x y _ rfl hS.1 hS.2.1 hS.2.2
  have hc : (Phys2.pts.image (fun a => ev a x y)).card = 5 := by rw [Phys2.pts_image]; exact hS.1
  have hm := from_rows hp Phys2.pts r s x y Phys2.pts_card hc (by decide) (by decide)
    hD hx hy (fun _ ha _ hb => Geo.two_bound hr hs ha hb)
  rwa [Phys2.pts_image] at hm

private theorem transport {p : ℕ} [Fact p.Prime] {M : Finset ℤ} {C B : Finset (ZMod p)}
    (hM : Short M C) (hCB : Prime019.HasAffineShape C B) : Short M B :=
  ⟨hM.1,hM.2.1,hM.2.2.1,Prime019.shape_trans hM.2.2.2 hCB⟩

theorem five_model {p : ℕ} [Fact p.Prime] (hp : 27 < p) (B : Finset (ZMod p)) (hc : B.card=5)
    (hf : Prime019.ProgressionFree B) (hs : (Prime019.reflections B).card ≤ 21) :
    ∃ M : Finset ℤ, Short M B ∧ Modular019.ProgressionFree M ∧
      (81 < p → (Modular019.reflections M).card = (Prime019.reflections B).card) := by
  obtain ⟨t,d,hd,x,y,h⟩ := PhysicalJoin.five_normalized hp hc hf hs
  have hex : ∃ M, Short M B := by
    rcases h with ⟨he,hx⟩ | ⟨he,hx⟩
    · obtain ⟨M,hM⟩ := first hp x y hx
      exact ⟨M,transport hM ⟨t,d,hd,he.symm⟩⟩
    · obtain ⟨M,hM⟩ := second hp x y hx
      exact ⟨M,transport hM ⟨t,d,hd,he.symm⟩⟩
  obtain ⟨M,hM⟩ := hex
  obtain ⟨v,e,he,hcast⟩ := hM.2.2.2
  have hfree : Prime019.ProgressionFree (M.image (fun n : ℤ => (n : ZMod p))) := by
    rw [hcast]
    exact Prime019.free_image he hf
  refine ⟨M,hM,NoWrap.integer_free hp hM.2.2.1 hfree,?_⟩
  intro h81
  rw [← NoWrap.reflection_eq h81 hM.2.2.1, hcast]
  change (Prime019.reflections (B.image (Prime019.affine v e))).card = (Prime019.reflections B).card
  rw [Prime019.reflections_image, card_image_of_injective _ (Prime019.affine_inj _ he)]

end IntegerLift
