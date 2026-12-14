module

public import Dihedral020.Rows020
public import Dihedral020.Relative

@[expose] public section

namespace Two020
open Finset

/-- Scale the second difference fibre to the first, where Hoffman's telescope applies. -/
theorem no_single {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (A B : Finset (G p))
    (support : ∀ x ∈ A, q p x=0 ∨ q p x=1) (rot : Rot A B)
    (counts : ∀ j, (fiber B j).card = 1) : False := by
  classical
  have prime : Nat.Prime p := Fact.out
  have cop : Nat.Coprime 2 p :=
    (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  let w := ZMod.unitOfCoprime 2 (Nat.coprime_mul_iff_right.mpr ⟨cop,cop⟩)
  have wtwo : (w : G p) = 2 := rfl
  let f (v : ↥B) := (↑(w⁻¹) : G p) * v.val
  have undo (v : G p) : (w : G p)*((↑(w⁻¹) : G p)*v)=v := by simp [←mul_assoc]
  have inj : Function.Injective (fun v : ↥B => q p (f v)) := by
    intro x y h
    have eqr := congrArg (fun a : ZMod p => q p (w : G p)*a) h
    change q p (w : G p) * q p ((↑(w⁻¹) : G p) * x.val) =
      q p (w : G p) * q p ((↑(w⁻¹) : G p) * y.val) at eqr
    rw [←map_mul,←map_mul,undo,undo] at eqr
    apply Subtype.ext
    exact Finset.card_le_one.mp (counts (q p y.val)).le _ (mem_fiber.mpr ⟨x.property,eqr⟩)
      _ (mem_fiber.mpr ⟨y.property,rfl⟩)
  have bc : Fintype.card ↥B = p := by
    rw [Fintype.card_coe, ←sum_rows B]
    simp [counts,ZMod.card]
  apply DihedralSquare.transversal_gap (by omega) bc f inj
  intro d hd
  change q p d = 1 at hd
  have hrow : q p ((w : G p)*d) = 2 := by rw [map_mul,hd,wtwo,map_ofNat,mul_one]
  obtain ⟨x,hx,y,hy,he⟩ := second_row hp support rot hrow
  refine ⟨⟨x,hx⟩,⟨y,hy⟩,?_⟩
  change (↑(w⁻¹) : G p)*x - (↑(w⁻¹) : G p)*y = d
  rw [←mul_sub,he,←mul_assoc]
  simp

end Two020
