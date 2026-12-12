import ChartSolve
import Physical
import Mathlib.Data.Finset.Max

namespace LiftCore

open Finset ChartSolve

def height (a r s : W) : ℤ :=
  a.1*det r s + a.2.1*numeratorX r s + a.2.2*numeratorY r s

theorem height_cast_of_root {p : ℕ} [Fact p.Prime] (a r s : W) {x y : ZMod p}
    (hD : (det r s : ZMod p) ≠ 0)
    (hx : x = (numeratorX r s : ZMod p)/(det r s : ZMod p))
    (hy : y = (numeratorY r s : ZMod p)/(det r s : ZMod p)) :
    (height a r s : ZMod p) = (det r s : ZMod p)*ev a x y := by
  have hx' := (eq_div_iff hD).mp hx
  have hy' := (eq_div_iff hD).mp hy
  simp only [height, ev, Int.cast_add, Int.cast_mul]
  rw [← hx', ← hy']
  ring

/-- Subtracting the least height gives explicit integer heights in `[0,27]`. -/
theorem lift_explicit {p : ℕ} [Fact p.Prime] (P : Finset W) (r s : W) (x y : ZMod p)
    (hP : P.card = 5) (hC : (P.image (fun a => ev a x y)).card = 5)
    (hD : (det r s : ZMod p) ≠ 0)
    (hx : x = (numeratorX r s : ZMod p)/(det r s : ZMod p))
    (hy : y = (numeratorY r s : ZMod p)/(det r s : ZMod p))
    (hwidth : ∀ a ∈ P, ∀ b ∈ P, (height a r s-height b r s).natAbs ≤ 27) :
    ∃ (M : Finset ℤ) (m : ℤ), M.card = 5 ∧ 0 ∈ M ∧ (∀ n ∈ M, 0 ≤ n ∧ n ≤ 27) ∧
      M.image (fun n : ℤ => (n : ZMod p)) =
        (P.image (fun a => ev a x y)).image (Prime019.affine (- (m : ZMod p)) (det r s : ZMod p)) := by
  let H := P.image (fun a => height a r s)
  have hPnon : P.Nonempty := card_pos.mp (by omega)
  have hH : H.Nonempty := hPnon.image _
  let m := H.min' hH
  have hm : m ∈ H := min'_mem H hH
  obtain ⟨b,hb,hbm⟩ := mem_image.mp hm
  let M := P.image (fun a => height a r s-m)
  have hzero : (0 : ℤ) ∈ M := mem_image.mpr ⟨b,hb,sub_eq_zero.mpr hbm⟩
  have hMwidth : ∀ n ∈ M, 0 ≤ n ∧ n ≤ 27 := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    have hmin : m ≤ height a r s := H.min'_le _ (mem_image_of_mem _ ha)
    have hn0 := sub_nonneg.mpr hmin
    have hd := hwidth a ha b hb
    rw [hbm] at hd
    exact ⟨hn0, by rcases Int.natAbs_eq (height a r s-m) with he | he <;> omega⟩
  have heq : M.image (fun n : ℤ => (n : ZMod p)) =
      (P.image (fun a => ev a x y)).image (Prime019.affine (- (m : ZMod p)) (det r s : ZMod p)) := by
    simp only [M, image_image]
    apply congrArg (fun f => P.image f)
    funext a
    simp only [Function.comp_apply, Int.cast_sub, height_cast_of_root a r s hD hx hy, Prime019.affine]
    ring
  have hcastCard : (M.image (fun n : ℤ => (n : ZMod p))).card = 5 := by
    rw [heq, card_image_of_injective _ (Prime019.affine_inj _ hD), hC]
  have hMle : M.card ≤ P.card := card_image_le
  have hMge : (M.image (fun n : ℤ => (n : ZMod p))).card ≤ M.card := card_image_le
  exact ⟨M,m,by omega,hzero,hMwidth,heq⟩

theorem lift {p : ℕ} [Fact p.Prime] (P : Finset W) (r s : W) (x y : ZMod p)
    (hP : P.card = 5) (hC : (P.image (fun a => ev a x y)).card = 5)
    (hD : (det r s : ZMod p) ≠ 0)
    (hx : x = (numeratorX r s : ZMod p)/(det r s : ZMod p))
    (hy : y = (numeratorY r s : ZMod p)/(det r s : ZMod p))
    (hwidth : ∀ a ∈ P, ∀ b ∈ P, (height a r s-height b r s).natAbs ≤ 27) :
    ∃ M : Finset ℤ, M.card = 5 ∧ 0 ∈ M ∧ (∀ n ∈ M, 0 ≤ n ∧ n ≤ 27) ∧
      Prime019.HasAffineShape (M.image (fun n : ℤ => (n : ZMod p))) (P.image (fun a => ev a x y)) := by
  obtain ⟨M,m,hcard,hzero,hsupport,heq⟩ := lift_explicit P r s x y hP hC hD hx hy hwidth
  exact ⟨M,hcard,hzero,hsupport,⟨- (m : ZMod p), _, hD, heq⟩⟩

end LiftCore
