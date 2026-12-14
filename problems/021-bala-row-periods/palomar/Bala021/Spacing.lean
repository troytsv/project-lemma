module

public import Bala021.FivePeriods

@[expose] public section

namespace Spectrum
open BalaPilot

variable {R : Type*} [CommRing R]

/-- A positive shift of the output which is not a shift of the ordered pair. -/
def Drop (t : ℕ) (c : R) (m : ℕ) : Prop :=
  ∃ e : ℕ, 0 < e ∧ repeats (c^t) c m e ∧
    ¬ (∀ n : ℕ, m < n → (c^t)^(n+e)-1 = (c^t)^n-1 ∧
       weight (c^t) c (n+e) = weight (c^t) c n)

theorem odd_of_minus {n : ℕ} (hn : (-1:R)^n = -1)
    (h : (-1:R) ≠ 1) : Odd n := by
  rcases Nat.even_or_odd n with he|ho
  · exact (h (hn.symm.trans he.neg_one_pow)).elim
  exact ho

theorem sign {n : ℕ} {x : R} (ho : Odd n) (hx : x^2 = 1) : x^n = x := by
  obtain ⟨k,rfl⟩ := ho
  rw [pow_succ,pow_mul,hx,one_pow,one_mul]

theorem spacing {c : R} {e t : ℕ} (hn : (-1:R) ≠ 1)
    (hf : c^2 - 2*c + 2 = 0) (he : Odd e)
    (hr : (c-2)^e = 1) (hb : c^t = -1) :
    ∃ u : ℕ, t = 2*u ∧ Odd u ∧ (c-2)^u = 1 := by
  have hs : c^2 = -((c-2)^2) := by linear_combination 2*hf
  have hce : (c^e)^2 = -1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hs, ← neg_one_mul, mul_pow,
      he.neg_one_pow, ← pow_mul (c-2), Nat.mul_comm 2 e, pow_mul, hr]
    simp
  have h2t : (-1:R)^t = 1 := by
    rw [← hce, ← pow_mul, Nat.mul_comm 2 t, pow_mul, ← pow_mul c e t, Nat.mul_comm e t,
      pow_mul, hb, he.neg_one_pow]
    ring
  rcases Nat.even_or_odd t with ht|ht
  · obtain ⟨u,hu⟩ := ht
    have et : t = 2*u := by omega
    rw [et,pow_mul,hs,← neg_one_mul,mul_pow,← pow_mul (c-2)] at hb
    have hu' : (-1:R)^u = -1 := by
      have aux := congrArg (fun v : R => v^e) hb
      simp only [mul_pow,← pow_mul (c-2),Nat.mul_comm (2*u) e,pow_mul (c-2) e,
        hr,one_pow,mul_one,he.neg_one_pow] at aux
      rw [← pow_mul,Nat.mul_comm u e,pow_mul,he.neg_one_pow] at aux
      exact aux
    refine ⟨u,et,odd_of_minus hu' hn,?_⟩
    have sq : ((c-2)^u)^2 = 1 := by
      rw [hu', neg_one_mul, neg_inj] at hb
      rw [← pow_mul,Nat.mul_comm u 2,hb]
    rw [← sign he sq, ← pow_mul, Nat.mul_comm u e, pow_mul, hr, one_pow]
  exact (hn (ht.neg_one_pow.symm.trans h2t)).elim

theorem first_iff [Finite R] [IsLocalRing R] {c : R} (hu : IsUnit c)
    (hn : (-1:R) ≠ 1) (t m : ℕ) :
    Drop t c m ↔ c^2 - 2*c + 2 = 0 ∧
      ∃ u : ℕ, t = 2*u ∧ Odd u ∧ (c-2)^u = 1 := by
  constructor
  · rintro ⟨e,_,late,fail⟩
    rw [BalaLift.coefficients (hu.pow t) hu, ordinary_dvd] at fail
    rcases late_obstruction (hu.pow t) hu late with ret | ⟨neg,hb,hf,_⟩
    · exact (fail ret).elim
    rw [hb] at neg
    have h := pure_of_late (hu.pow t) hu late 1 (by decide)
    rw [Nat.add_comm 1 e, geometric hb hf, show row (c^t) c 1 = 1 by simp [row,weight]] at h
    exact ⟨hf,spacing hn hf (odd_of_minus neg hn) h hb⟩
  · rintro ⟨hf,u,rfl,odd,hr⟩
    have hb : c^(2*u) = -1 := by
      have hs : c^2 = -((c-2)^2) := by linear_combination 2*hf
      rw [pow_mul,hs,← neg_one_mul,mul_pow,odd.neg_one_pow,← pow_mul (c-2),
        Nat.mul_comm 2 u,pow_mul,hr]
      simp
    refine ⟨u,by obtain ⟨v,hv⟩ := odd; omega, ?_, ?_⟩
    · intro n h
      cases n with
      | zero => omega
      | succ n => rw [Nat.succ_add, geometric hb hf, geometric hb hf, pow_add,hr,mul_one]
    · rw [BalaLift.coefficients (hu.pow _) hu, ordinary_dvd]
      intro ret
      have bad := ret.1
      rw [hb,odd.neg_one_pow] at bad
      exact hn bad

end Spectrum
