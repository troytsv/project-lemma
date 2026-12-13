import FivePeriods
import Expected

namespace Review021

theorem archive_accepted : ArchiveShape := @BalaLift.cancellation

theorem same_statement : ArchiveShape ↔ Claim := by
  constructor
  · intro h a ha
    obtain ⟨c, hc⟩ := h a ha
    dsimp only at hc ⊢
    rw [Nat.cast_pow, Nat.cast_ofNat] at hc
    obtain ⟨hc5, hq, ht, ho, hp⟩ := hc
    exact ⟨c, hc5, Int.modEq_zero_iff_dvd.mpr hq, ht, fun m e _ => ⟨ho m e, hp m e⟩⟩
  · intro h a ha
    obtain ⟨c,hc5,hq,ht,rest⟩ := h a ha
    refine ⟨c, ?_⟩
    dsimp only
    rw [Nat.cast_pow, Nat.cast_ofNat]
    refine ⟨hc5, Int.modEq_zero_iff_dvd.mp hq, ht, ?_, ?_⟩
    · intro m e
      cases e with
      | zero => simp [Int.ModEq]
      | succ e => exact (rest m (e+1) (Nat.succ_pos e)).1
    · intro m e
      cases e with
      | zero => simp [Int.ModEq]
      | succ e => exact (rest m (e+1) (Nat.succ_pos e)).2

theorem requested : Claim := same_statement.mp archive_accepted

#print axioms BalaLift.cancellation
#print axioms archive_accepted
#print axioms same_statement
#print axioms requested

end Review021
