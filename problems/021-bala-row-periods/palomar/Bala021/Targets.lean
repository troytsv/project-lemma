module

public import Bala021.Index

@[expose] public section

namespace Spectrum
variable {p a u : ℕ} [Fact p.Prime] [NeZero a]

theorem solutions (hp : Odd p) (t : ℕ) (c : ℤ) :
    let d := orderOf (-4:ZMod (p^a))
    Test (p^a) t c ↔ Odd d ∧ c ≡ C d [ZMOD (↑(p^a : ℕ) : ℤ)] ∧
      (↑(p^a : ℕ) : ℤ) ∣ K d ∧ ∃ q, Odd q ∧ t = 2*(d*q) := by
  refine ⟨minimal_index hp,?_⟩
  rintro ⟨ho,hc,hk,q,hq,rfl⟩
  have hd := (index_iff ho c).mpr ⟨hc,hk⟩
  have hh := (test_iff _ _ _).mp hd
  obtain ⟨hf,v,hv,_,hr⟩ := (explicit_iff _ (two (a:=a) hp).2 _).mpr hh
  apply (test_iff _ _ _).mpr
  apply (explicit_iff _ (two hp).2 _).mp
  exact ⟨hf,_,rfl,ho.mul hq,by rw [Nat.eq_of_mul_eq_mul_left (by decide : 0<2) hv,pow_mul,hr,one_pow]⟩

def Exact (P t : ℕ) (c : ℤ) (d : ℕ) : Prop :=
  ∀ m e, (Outputs P t c m e ↔ d ∣ e) ∧ (Coeff P t c m e ↔ 2*d ∣ e)

theorem primitive (hp : Odd p) (ho : Odd u) (hk : (↑(p^a : ℕ) : ℤ) ∣ K u)
    (he : orderOf (2:ZMod (p^a)) = 4*u) :
    IsUnit (C u:ZMod (p^a)) ∧ Exact (p^a) (2*u) (C u) u := by
  have h := (index_iff ho (C u)).mpr ⟨Int.ModEq.refl _,hk⟩
  have hu := unit_of_test hp h
  have hs := shift_lengths hp _ _ hu h
  obtain ⟨_,_,_,q,_,hq⟩ := minimal_index hp h
  let d := orderOf (-4:ZMod (p^a))
  have hd : d ∣ u := ⟨q,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq⟩
  have hx : (2:ZMod (p^a))^(4*d)=1 := by
    rw [pow_mul,show (2:ZMod (p^a))^4=(-4)^2 by ring,← pow_mul,Nat.mul_comm,pow_mul,
      pow_orderOf_eq_one,one_pow]
  have hdiv := orderOf_dvd_of_pow_eq_one hx
  rw [he] at hdiv
  have hdu : d=u := Nat.dvd_antisymm hd (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<4) hdiv)
  refine ⟨hu,?_⟩
  unfold Exact
  unfold d at hdu
  rw [hdu] at hs
  exact hs.2.2

end Spectrum
