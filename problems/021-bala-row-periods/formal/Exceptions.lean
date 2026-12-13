import Targets
namespace Spectrum

def Realizes (P u : ℕ) : Prop :=
  0 < u ∧ ∃ (t : ℕ) (c : ℤ), 0 < t ∧ IsUnit (c:ZMod P) ∧ Exact P t c u

theorem criterion {p a u : ℕ} [Fact p.Prime] [NeZero a] (hp : Odd p) :
    Realizes (p^a) u ↔ Odd u ∧ (↑(p^a : ℕ) : ℤ) ∣ K u ∧
      orderOf (-4:ZMod (p^a)) = u := by
  constructor
  · rintro ⟨hu,t,c,_,hc,H⟩
    have fail : ¬ (2*u ∣ u) := fun h => by have := Nat.le_of_dvd hu h; omega
    have ht := (physical hp t 0 c hc).mp
      ⟨u,hu,(H 0 u).1.mpr dvd_rfl,mt (H 0 u).2.mp fail⟩
    have hs := (shift_lengths hp t c hc ht).2.2
    have he : orderOf (-4:ZMod (p^a)) = u :=
      Nat.dvd_antisymm ((hs 0 u).1.mp ((H 0 u).1.mpr dvd_rfl))
        ((H 0 _).1.mp ((hs 0 _).1.mpr dvd_rfl))
    have hh := minimal_index hp ht
    dsimp only at hh
    rw [he] at hh
    exact ⟨hh.1,hh.2.2.1,he⟩
  · rintro ⟨ho,hk,he⟩
    have ht := (index_iff ho (C u)).mpr ⟨Int.ModEq.refl _,hk⟩
    have hc := unit_of_test hp ht
    have hs := (shift_lengths hp _ _ hc ht).2
    rw [he] at hs
    exact ⟨hs.1,2*u,C u,by have := hs.1; omega,hc,hs.2⟩

theorem order_five {P : ℕ} (h : (P:ℤ) ∣ 5) : orderOf (-4:ZMod P) = 1 := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  push_cast at hz
  rw [show (-4:ZMod P) = 1 by linear_combination -hz,orderOf_one]

theorem miss_three {p a : ℕ} [Fact p.Prime] [NeZero a] (hp : Odd p) :
    ¬ Realizes (p^a) 3 := by
  intro h
  obtain ⟨_,hk,hord⟩ := (criterion hp).mp h
  rw [show K 3 = 5 by decide] at hk
  rw [order_five hk] at hord
  contradiction

theorem miss_five {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    ¬ Realizes p 5 := by
  intro h
  obtain ⟨_,hk,hord⟩ := (criterion (a:=1) hp).mp (by simpa using h : Realizes (p^1) 5)
  rw [show K 5 = 25 by decide,pow_one] at hk
  have h25 : p ∣ 5^2 := by
    norm_num
    exact_mod_cast hk
  have h5 : p ∣ 5 := (Fact.out : p.Prime).dvd_of_dvd_pow h25
  have hf : (p:ℤ) ∣ 5 := by exact_mod_cast h5
  rw [pow_one,order_five hf] at hord
  contradiction

theorem five : Realizes (5^2) 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (criterion (by decide : Odd 5)).mpr ⟨by decide,by decide,orderOf_eq_prime (by decide) (by decide)⟩

theorem one : Realizes 5 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h : Realizes (5^1) 1 :=
    (criterion (by decide : Odd 5)).mpr ⟨by decide,by decide,order_five (by decide)⟩
  simpa using h

#print axioms criterion
#print axioms miss_three
#print axioms miss_five
#print axioms five
#print axioms one
end Spectrum
