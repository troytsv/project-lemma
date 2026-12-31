import TraceMaxima
import TraceCutoff

/- Apply the arithmetic of the cutoff to the two proved length-(t+2) maxima. -/
namespace ShortTrace.Sharp
set_option autoImplicit false
open Cutoff
variable {t q : Nat}

theorem criterion (ht : 3 ≤ t) (hq : 2 ≤ q) :
    Forced t q ↔ 2 ≤ (q - 1) / t ∧ (q - 1) % t < (q - 1) / t :=
  Cutoff.criterion secondMaximum noConstantMaximum ht hq

theorem lastException (ht : 3 ≤ t) :
    ∃ C : Code (t + 2) (t ^ 2),
      Largest t C ∧ NoConstant C ∧ C.length = t ^ 2 + t - 2 :=
  Cutoff.lastException secondMaximum noConstantMaximum ht

theorem beforeLast (ht : 3 ≤ t) : Forced t (t ^ 2 - 1) :=
  Cutoff.beforeLast secondMaximum noConstantMaximum ht

theorem eventual (ht : 3 ≤ t) (B : Nat) :
    (∀ q : Nat, B ≤ q → Forced t q) ↔ t ^ 2 + 1 ≤ B :=
  Cutoff.eventual secondMaximum noConstantMaximum ht B

end ShortTrace.Sharp
