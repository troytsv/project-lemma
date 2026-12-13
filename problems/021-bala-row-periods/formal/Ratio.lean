import Explicit
namespace Spectrum
open BalaPilot

variable {R : Type*} [CommRing R]
theorem order_m1 (hn : (-1:R) ≠ 1) : orderOf (-1:R) = 2 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact orderOf_eq_prime (by ring) hn

theorem residue_order {c : R} (h : c^2-2*c+2=0) {u : ℕ} (ho : Odd u)
    (hr : (c-2)^u=1) :
    orderOf (c-2) = orderOf (-4:R) ∧ Odd (orderOf (c-2)) := by
  have dv := orderOf_dvd_of_pow_eq_one hr
  have cop : (orderOf (c-2)).Coprime 2 :=
    (Nat.coprime_two_right.mpr ho).of_dvd_left dv
  have cop4 : (orderOf (c-2)).Coprime 4 := cop.pow_right 2
  exact ⟨(fourth h ▸ cop4.orderOf_pow : orderOf (-4:R) = orderOf (c-2)).symm,
    Nat.coprime_two_right.mp cop⟩

theorem periods [Finite R] [IsLocalRing R] {t m : ℕ} {c : R} (hc : IsUnit c)
    (hn : (-1:R) ≠ 1) (h : Drop t c m) :
    let d := orderOf (-4:R)
    Odd d ∧ 0 < d ∧ unitPeriod (c^t) c = d ∧ ordinary (c^t) c = 2*d := by
  classical
  obtain ⟨hf,u,rfl,odd,hr⟩ := (first_iff hc hn t m).mp h
  obtain ⟨he,ho⟩ := residue_order hf odd hr
  have hs : c^2 = -((c-2)^2) := by linear_combination 2*hf
  have hb : c^(2*u) = -1 := by
    rw [pow_mul,hs,← neg_one_mul,mul_pow,odd.neg_one_pow,← pow_mul (c-2),
      Nat.mul_comm 2 u,pow_mul,hr]
    simp
  have hw : weight (-1) c 2 = (c-2)^2 := by
    rw [weight,Nat.choose_self,pow_one,hs]; ring
  have cop := Nat.coprime_two_right.mpr ho
  have hpos : 0 < orderOf (c-2) := by obtain ⟨i,hi⟩ := ho; omega
  dsimp only
  rw [← he]
  refine ⟨ho,hpos,?_,?_⟩
  · rw [unitPeriod,ite_eq_left ⟨hb,hf⟩]
  · rw [ordinary,hb,order_m1 hn,hw,cop.orderOf_pow]

theorem no_difference [Finite R] [IsLocalRing R] {t m : ℕ} {c : R} (hc : IsUnit c)
    (h : ¬ Drop t c m) : unitPeriod (c^t) c = ordinary (c^t) c := by
  have hb := hc.pow t
  apply Nat.dvd_antisymm
  · exact (unit_iff hb hc m _).mp (fun n hn => reset
      ((ordinary_dvd (c^t) c _).mp dvd_rfl).1
      ((ordinary_dvd (c^t) c _).mp dvd_rfl).2 n (by omega))
  · by_contra bad
    refine h ⟨_,unitPeriod_pos hb hc,(unit_iff hb hc m _).mpr dvd_rfl,?_⟩
    rwa [BalaLift.coefficients hb hc]

#print axioms periods
#print axioms no_difference
end Spectrum
