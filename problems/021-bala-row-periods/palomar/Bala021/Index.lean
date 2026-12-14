module

public import Bala021.Original

@[expose] public section

namespace Spectrum
open BalaPilot

def K (u : ℕ) : ℤ :=
  let A : ℤ := (-4)^(u/4)
  if u%4=1 then 2*A^2+2*A+1 else 8*A^2-4*A+1

def C (u : ℕ) : ℤ :=
  let A : ℤ := (-4)^(u/4)
  if u%4=1 then -2*A else 2-4*A

theorem index_iff {P u : ℕ} (ho : Odd u) (c : ℤ) :
    Test P (2*u) c ↔ c ≡ C u [ZMOD (P:ℤ)] ∧ (P:ℤ) ∣ K u := by
  obtain ⟨j,hj⟩ := ho
  constructor
  · rintro ⟨k,h⟩
    dsimp only at h
    rcases h with ⟨ht,hc,hk⟩|⟨ht,hc,hk⟩
    · simp only [K,C,show u/4=k by omega, ite_eq_left (show u%4=1 by omega)]
      exact ⟨hc,hk⟩
    · simp only [K,C,show u/4=k by omega, ite_eq_right (show u%4≠1 by omega)]
      exact ⟨hc,hk⟩
  · intro h
    refine ⟨u/4,?_⟩
    by_cases he : u%4=1
    · simp only [K,C,ite_eq_left he] at h
      exact Or.inl ⟨by omega,h⟩
    · simp only [K,C,ite_eq_right he] at h
      exact Or.inr ⟨by omega,h⟩

variable {p a : ℕ} [Fact p.Prime] [NeZero a]

theorem unit_of_test (hp : Odd p) {t : ℕ} {c : ℤ} (h : Test (p^a) t c) :
    IsUnit (c : ZMod (p^a)) := by
  have h2 := (two (a:=a) hp).2
  have hf := ((explicit_iff _ h2 _).mpr ((test_iff _ _ _).mp h)).1
  let x : ZMod (p^a) := c
  have eq : x * (2-x) = 2 := by
    dsimp only [x]
    linear_combination -hf
  have hmul : IsUnit (x*(2-x)) := by rw [eq]; exact h2
  exact isUnit_of_mul_isUnit_left hmul

theorem minimal_index (hp : Odd p) {t : ℕ} {c : ℤ} (h : Test (p^a) t c) :
    let d := orderOf (-4:ZMod (p^a))
    Odd d ∧ c ≡ C d [ZMOD (↑(p^a : ℕ) : ℤ)] ∧ (↑(p^a : ℕ) : ℤ) ∣ K d ∧
      ∃ q, Odd q ∧ t=2*(d*q) := by
  have h2 := (two (a:=a) hp).2
  obtain ⟨hf,u,ht,ho,hr⟩ := (explicit_iff _ h2 _).mpr ((test_iff _ _ _).mp h)
  obtain ⟨he,hodd⟩ := residue_order hf ho hr
  let d := orderOf (-4:ZMod (p^a))
  have od : Odd d := by rw [he] at hodd; exact hodd
  have htest : Test (p^a) (2*d) c := by
    apply (test_iff _ _ _).mpr
    apply (explicit_iff _ h2 _).mp
    exact ⟨hf,d,rfl,od,by rw [show d = _ from he.symm]; exact pow_orderOf_eq_one _⟩
  obtain ⟨hc,hk⟩ := (index_iff od _).mp htest
  have dv := orderOf_dvd_of_pow_eq_one hr
  rw [he] at dv
  obtain ⟨q,hq⟩ := dv
  have hqo : Odd q := Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr ho).of_dvd_left
    ⟨d,by rw [Nat.mul_comm q]; exact hq⟩)
  exact ⟨od,hc,hk,q,hqo,by rw [ht,hq]⟩

end Spectrum
