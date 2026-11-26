import TradeMasks

namespace CoverForty.LowTrade
open Finset Incidence ElevenCore BranchPrice

def obstruction {k : ℕ} (left right : Fin k → ℕ) (minimum : ℕ) : Prop :=
  ∀ {B : Blocks}, (∀ i, (B i).card ≤ 12) → L14.CoversPairs B →
    minimum ≤ (doubledTypes B).card → ∀ slots : Fin k × Bool ↪ Point,
      (∀ j, row B (slots (j,false)) = maskRow (left j)) →
      (∀ j, row B (slots (j,true)) = maskRow (right j)) →
      (∀ j y, row B y = row B (slots (j,false)) → y = slots (j,false)) →
      (∀ j, maskRow (right j) ∉ doubledTypes B) → False

private theorem obstruction_of {k n : ℕ} {left right : Fin k → ℕ}
    (size : 6 < n + k) (four : ∀ j, (maskRow (right j)).card = 4)
    (inj : Function.Injective (fun j => maskRow (right j)))
    (counts : ∀ i : Block, (univ.filter (fun j => (left j).testBit i.val)).card =
      (univ.filter (fun j => (right j).testBit i.val)).card) : obstruction left right n := by
  intro B cap cov low slots l r s f
  have h := mask_trade_budget cap cov slots left right l r s f four inj counts
  omega

/-- The archived four-double positive control contains a balanced four-for-four trade. -/
theorem four_control : obstruction ![1170,1314,2212,2324] ![1172,1316,2210,2322] 4 :=
  obstruction_of (by decide) (by decide +kernel)
    (by unfold Function.Injective; decide +kernel) (by decide +kernel)

/-- The two surviving exact-five layouts each have a basic-resource control
that the exchange argument rules out independently of triple matching. -/
theorem five_controls : obstruction ![2092,2130] ![2124,2098] 5 ∧
    obstruction ![4184,8292] ![8280,4196] 5 :=
  ⟨obstruction_of (by decide) (by decide +kernel)
    (by unfold Function.Injective; decide +kernel) (by decide +kernel),
   obstruction_of (by decide) (by decide +kernel)
    (by unfold Function.Injective; decide +kernel) (by decide +kernel)⟩

#print axioms four_control
#print axioms five_controls
end CoverForty.LowTrade
