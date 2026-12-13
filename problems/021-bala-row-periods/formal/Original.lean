import Ratio
namespace Spectrum
open BalaPilot Finset

def Outputs (P t : ℕ) (c : ℤ) (m e : ℕ) : Prop :=
  ∀ n : ℕ, m < n →
    (∑ k ∈ range (n+e), c^(k+t*k.choose 2) *
      ∏ j ∈ Ico (k+1) (n+e), (c^(t*j)-1)) ≡
    (∑ k ∈ range n, c^(k+t*k.choose 2) *
      ∏ j ∈ Ico (k+1) n, (c^(t*j)-1)) [ZMOD (P:ℤ)]

def Coeff (P t : ℕ) (c : ℤ) (m e : ℕ) : Prop :=
  ∀ n : ℕ, m < n →
    c^(t*(n+e))-1 ≡ c^(t*n)-1 [ZMOD (P:ℤ)] ∧
    c^((n+e)+t*(n+e).choose 2) ≡ c^(n+t*n.choose 2) [ZMOD (P:ℤ)]

def Test (P t : ℕ) (c : ℤ) : Prop :=
  ∃ k : ℕ, let z : ℤ := (-4)^k
          (t = 8*k+2 ∧ c ≡ -2*z [ZMOD (P:ℤ)] ∧ (P:ℤ) ∣ 2*z^2+2*z+1) ∨
          (t = 8*k+6 ∧ c ≡ 2-4*z [ZMOD (P:ℤ)] ∧ (P:ℤ) ∣ 8*z^2-4*z+1)

theorem test_iff (P t : ℕ) (c : ℤ) : Test P t c ↔ selects (c:ZMod P) t := by
  simp only [Test, selects, ← ZMod.intCast_eq_intCast_iff,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

theorem out (P t : ℕ) (c : ℤ) (m e : ℕ) :
    Outputs P t c m e ↔ repeats ((c:ZMod P)^t) c m e := by
  change (∀ n : ℕ, m < n → original t c (n+e) ≡ original t c n [ZMOD (P:ℤ)]) ↔ _
  simp only [← ZMod.intCast_eq_intCast_iff,cast_original]
  rfl

theorem cof (P t : ℕ) (c : ℤ) (m e : ℕ) :
    Coeff P t c m e ↔ (∀ n : ℕ, m < n →
      ((c:ZMod P)^t)^(n+e)-1 = ((c:ZMod P)^t)^n-1 ∧
      weight ((c:ZMod P)^t) c (n+e) = weight ((c:ZMod P)^t) c n) := by
  simp only [Coeff, ← ZMod.intCast_eq_intCast_iff, Int.cast_sub, Int.cast_pow, Int.cast_one,
    weight, ← pow_mul, ← pow_add]

variable {p a : ℕ} [Fact p.Prime] [NeZero a]

theorem two (hp : Odd p) :
    (-1:ZMod (p^a)) ≠ 1 ∧ IsUnit (2:ZMod (p^a)) := by
  have h : IsUnit (2:ZMod (p^a)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (p^a)).2
      ((Nat.coprime_two_left.mpr hp).pow_right a)
  refine ⟨fun he => h.ne_zero ?_,h⟩
  linear_combination -he

theorem physical (hp : Odd p) (t m : ℕ) (c : ℤ) (hc : IsUnit (c:ZMod (p^a))) :
    (∃ e : ℕ, 0 < e ∧ Outputs (p^a) t c m e ∧ ¬ Coeff (p^a) t c m e) ↔
      Test (p^a) t c := by
  simp only [out,cof,test_iff]
  exact fixed hc (two hp).1 (two hp).2 t m

theorem shift_lengths (hp : Odd p) (t : ℕ) (c : ℤ) (hc : IsUnit (c:ZMod (p^a)))
    (h : Test (p^a) t c) :
    let d := orderOf (-4:ZMod (p^a))
    Odd d ∧ 0 < d ∧ ∀ m e : ℕ,
      (Outputs (p^a) t c m e ↔ d ∣ e) ∧ (Coeff (p^a) t c m e ↔ 2*d ∣ e) := by
  obtain ⟨ho,hp0,h1,h2⟩ := periods hc (two hp).1
    ((fixed hc (two hp).1 (two hp).2 t 0).mpr ((test_iff _ _ _).mp h))
  exact ⟨ho,hp0,fun m e => by
    rw [out,cof,unit_iff (hc.pow t) hc,BalaLift.coefficients (hc.pow t) hc,h1,h2]
    trivial⟩

#print axioms physical
#print axioms shift_lengths
end Spectrum
