module

public import Proof.Vouchers

@[expose] public section
namespace Thin.Loss
open Fold Crown
variable {r a : Int}
structure Account (B : Board r 2 a) : Prop where
  full : ∀ ⦃q⦄, X r q → Double B.grid (Vsite q)
  origin : ∀ ⦃p q⦄, B.chosen p q → X r q → ¬Y r p → ∃ c, Claim r c p q
  unique : ∀ ⦃c p q u v⦄, B.chosen p q → Claim r c p q → B.chosen u v → Claim r c u v →
    p=u ∧ q=v

namespace Board
variable (B : Board r 2 a)

theorem signOf {p q} (h : B.chosen p q) : ∃ s, B.aux q=B.mark p+signed s := by
  rcases h.2.2.2 with x|x
  · exact ⟨true,x.symm⟩
  exact ⟨false,show B.aux q=B.mark p+(-1) by omega⟩

theorem ofSign {p q s} (v : inked r 2 p) (x : X r q) (o : 0<B.aux q)
    (h : B.aux q=B.mark p+signed s) : B.chosen p q := by
  exact ⟨B.dark v,avail (ringed x),o,by unfold signed at h;split at h <;> omega⟩

end Board
end Thin.Loss
