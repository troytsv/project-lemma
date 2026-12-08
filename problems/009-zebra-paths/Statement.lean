import Path

/-!
# Problem 009 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

See `formal/Path.lean` for `HasZebraPath`, including cell adjacency,
path simplicity and the move with coordinate differences 2 and 3.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Zebra.five_eleven`. -/
def claim_maximum_5x11 : Prop :=
  IsGreatest {t : ℕ | Zebra.HasZebraPath 5 11 t} 54

/-- Proof: `Zebra.five_twelve`. -/
def claim_maximum_5x12 : Prop :=
  IsGreatest {t : ℕ | Zebra.HasZebraPath 5 12 t} 59

/-- Proof: `Zebra.five_thirteen`. -/
def claim_maximum_5x13 : Prop :=
  IsGreatest {t : ℕ | Zebra.HasZebraPath 5 13 t} 63

/-- Proof: `Zebra.fifteen_nine`. -/
def claim_maximum_15x9 : Prop :=
  IsGreatest {t : ℕ | Zebra.HasZebraPath 15 9 t} 133

end RefereeStatement
