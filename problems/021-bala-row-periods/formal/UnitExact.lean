import UnitPeriod

namespace BalaPilot
variable {R : Type*} [CommRing R] {b c : R}

theorem geometric (hb : b = -1) (hq : c^2-2*c+2 = 0) (k : ℕ) :
    row b c (k+1) = (c-2)^k := by
  have pair (n : ℕ) :
      row b c (n+1) = (c-2)^n ∧
      weight b c (n+1) = (c-1-b^(n+1))*(c-2)^n := by
    induction n with
    | zero => simp [row, weight, hb]
    | succ n ih =>
      rw [step, wstep b c (n+1), ih.1, ih.2, pow_succ (c-2)]
      have hh : (b^(n+1))^2 = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, hb]
        simp
      rw [pow_succ b (n+1)]
      have he : b^(n+1)*b = -(b^(n+1)) := by rw [hb]; ring
      rw [he]
      constructor
      · ring
      · linear_combination (c-2)^n * ((b^(n+1)-1)*hq - c*hh)
  exact (pair k).1

noncomputable def unitPeriod (b c : R) : ℕ := by
  classical
  exact if b = -1 ∧ c^2-2*c+2 = 0 then orderOf (c-2) else ordinary b c

variable [Finite R] [IsLocalRing R]

omit [IsLocalRing R] in
theorem unitPeriod_pos (hb : IsUnit b) (hc : IsUnit c) : 0 < unitPeriod b c := by
  classical
  unfold unitPeriod
  split
  · rename_i h
    apply unit_order_pos
    have he : (c-2)^2 = -(c^2) := by linear_combination 2*h.2
    have hu : IsUnit ((c-2)^2) := he.symm ▸ (hc.pow 2).neg
    rw [pow_two] at hu
    exact isUnit_of_mul_isUnit_left hu
  · exact ordinary_pos hb hc

theorem unit_iff (hb : IsUnit b) (hc : IsUnit c) (m e : ℕ) :
    repeats b c m e ↔ unitPeriod b c ∣ e := by
  classical
  unfold unitPeriod
  split
  · rename_i h
    rw [orderOf_dvd_iff_pow_eq_one]
    constructor
    · intro late
      have h1 := pure_of_late hb hc late 1 (by decide)
      rw [Nat.add_comm, geometric h.1 h.2, show row b c 1 = 1 by simp [row, weight]] at h1
      exact h1
    · intro hr n hn
      cases n with
      | zero => omega
      | succ n =>
        rw [Nat.succ_add, geometric h.1 h.2, geometric h.1 h.2, pow_add, hr, mul_one]
  · rename_i h
    rw [ordinary_dvd]
    constructor
    · intro late
      rcases late_obstruction hb hc late with x | ⟨_,hm,hq,_⟩
      · exact x
      · exact (h ⟨hm,hq⟩).elim
    · rintro ⟨hx, hy⟩ n hn
      exact reset hx hy n (by omega)

theorem five_iff (hb : IsUnit b) (hc : IsUnit c) (m e : ℕ) :
    repeats b c m e ↔ ∀ n : ℕ, 1 ≤ n → n ≤ 5 → row b c (n+e) = row b c n := by
  constructor
  · exact fun h n hn _ => pure_of_late hb hc h n hn
  · intro out
    rcases five hb hc e out with ⟨hx,hy⟩ | ⟨_,hm,hq,_⟩
    · exact fun n hn => reset hx hy n (by omega)
    · rw [unit_iff hb hc, unitPeriod, ite_eq_left ⟨hm,hq⟩, orderOf_dvd_iff_pow_eq_one]
      have h1 := out 1 (by decide) (by decide)
      rw [Nat.add_comm, geometric hm hq, show row b c 1 = 1 by simp [row, weight]] at h1
      exact h1

#print axioms unitPeriod_pos
#print axioms unit_iff
#print axioms five_iff
end BalaPilot
