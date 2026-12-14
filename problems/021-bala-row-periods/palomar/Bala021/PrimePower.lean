module

public import Bala021.UnitExact
public import Bala021.NilStart
public import Mathlib.RingTheory.ZMod.LocalRing

@[expose] public section

namespace BalaPilot
variable {R : Type*} [CommRing R]

noncomputable def localStart (t a : ℕ) (c : R) : ℕ := by
  classical
  exact if IsUnit c then 0 else nilStart t a c

noncomputable def localPeriod (t : ℕ) (c : R) : ℕ := by
  classical
  exact if IsUnit c then unitPeriod (c^t) c else signPeriod R

theorem localPeriod_pos [Finite R] (t : ℕ) (c : R) : 0 < localPeriod t c := by
  classical
  unfold localPeriod
  split
  · rename_i hc
    exact unitPeriod_pos (hc.pow t) hc
  · unfold signPeriod
    split <;> decide

variable {p a t m e : ℕ} [hp : Fact p.Prime] [NeZero a]

omit [NeZero a] in
theorem nonunit_pow {c : ZMod (p^a)} (hc : ¬ IsUnit c) : c^a = 0 := by
  obtain ⟨x,rfl⟩ := ZMod.natCast_zmod_surjective c
  have hx : p ∣ x := by
    by_contra h
    apply hc
    rw [ZMod.isUnit_iff_coprime]
    exact (hp.out.coprime_iff_not_dvd.mpr h).symm.pow_right _
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow_of_dvd hx a

theorem prime_iff (c : ZMod (p^a)) (ht : 0 < t) (he : 0 < e) :
    repeats (c^t) c m e ↔ localStart t a c ≤ m ∧ localPeriod t c ∣ e := by
  classical
  by_cases hc : IsUnit c
  · simpa only [localStart, localPeriod, ite_eq_left hc, Nat.zero_le, true_and] using
      (unit_iff (hc.pow t) hc m e)
  · simpa only [localStart, localPeriod, ite_eq_right hc] using
      (nil_iff (m := m) ht hc (nonunit_pow hc) he)

end BalaPilot
