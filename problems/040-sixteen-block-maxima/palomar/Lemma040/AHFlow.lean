module

public import Lemma040.HSHeads
public import Lemma040.HSRates
public import Lemma040.AHBook6

@[expose] public section

namespace Cov.HighSuffix.All
set_option autoImplicit false
set_option maxRecDepth 12288
set_option maxHeartbeats 9000000

/-- The suffix starts on the ordered list of retained families, including every row
    of each family in the order used by the root check. -/
theorem retained : t6.rows = Pilot.k :=
  eq_of_beq (by decide +kernel : (t6.rows == Pilot.k) = true)

/-- The counts concern positions in the checked stream. A zero retains that
    family, and a positive word certifies a direct bill. -/
theorem statistics :
    Flow PreJoin.Book.r6 Pilot.w t6.rows ∧
    PreJoin.Book.r6.length = 1225 ∧ Pilot.w.length = 1225 ∧
    t6.rows.length = 242 ∧ Pilot.w.count 0 = 242 ∧
    Pilot.w.length - Pilot.w.count 0 = 983 := by
  rw [retained]
  exact ⟨Pilot.f, PreJoin.Book.b6.full.2.2.1, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Every six-row book entry has a finite derivation through at most eleven rows. -/
theorem pay (d6 : Ready 6 t6) : ∀ A ∈ Cov.PreJoin.Book.r6, Cov.HighSuffix.Derivation A := by
  intro A ha
  rcases Pilot.f.gives A ha with ⟨d,u,cert⟩ | hk
  · have valid := PreJoin.Book.b6.full.1 A (by rw [PreJoin.Book.b6.stream]; exact ha)
    exact .price valid.1 (by rw [valid.2]; decide) (asPrice valid.1 cert)
  · exact (d6 A (by rw [retained]; exact hk)).2

end Cov.HighSuffix.All
