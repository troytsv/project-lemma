module

public import Mathlib.FieldTheory.Finite.Basic
public import Bala021.LiftStep

@[expose] public section

namespace Spectrum

theorem descends {P Q t : ℕ} {c : ℤ} (dv : P ∣ Q) (h : Test Q t c) :
    Test P t c := by
  have de : (P:ℤ) ∣ (Q:ℤ) := by exact_mod_cast dv
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  dsimp only at hk ⊢
  rcases hk with ⟨ht,hc,hf⟩|⟨ht,hc,hf⟩
  · exact Or.inl ⟨ht,Int.modEq_iff_dvd.mpr (de.trans (Int.modEq_iff_dvd.mp hc)),de.trans hf⟩
  · exact Or.inr ⟨ht,Int.modEq_iff_dvd.mpr (de.trans (Int.modEq_iff_dvd.mp hc)),de.trans hf⟩

def Early (P t : ℕ) (c : ℤ) (m : ℕ) : Prop :=
  IsUnit (c:ZMod P) ∧ ∃ e : ℕ, 0 < e ∧ Outputs P t c m e ∧ ¬ Coeff P t c m e

variable {p : ℕ} [Fact p.Prime]

theorem early_iff {a : ℕ} [NeZero a] (hp : Odd p) (t : ℕ) (c : ℤ) (m : ℕ) :
    Early (p^a) t c m ↔ Test (p^a) t c := by
  constructor
  · exact fun ⟨hu,h⟩ => (physical hp t m c hu).mp h
  · exact fun h => ⟨unit_of_test hp h,(physical hp t m c (unit_of_test hp h)).mpr h⟩

theorem base (hp : Odd p) (t : ℕ) (c : ℤ) (m : ℕ) :
    Early p t c m ↔ Test p t c := by simpa using early_iff (a:=1) hp t c m

theorem iterateUp (hp : Odd p) {t c} (ht : Test p t c) (j : ℕ) :
    ∃ b : ℤ, b ≡ c [ZMOD (p:ℤ)] ∧ Test (p^(j+1)) (t*p^j) b := by
  induction j with
  | zero => exact ⟨c,Int.ModEq.refl _,by simpa using ht⟩
  | succ j ih =>
    obtain ⟨b,hb,he⟩ := ih
    obtain ⟨v,hv,hw⟩ := liftStep hp he
    have hd : (p:ℤ) ∣ (↑(p^(j+1) : ℕ):ℤ) := by
      exact_mod_cast dvd_pow_self p (Nat.succ_ne_zero j)
    refine ⟨v,(Int.modEq_iff_dvd.mpr (hd.trans (Int.modEq_iff_dvd.mp hv))).trans hb,?_⟩
    rwa [pow_succ p j,← Nat.mul_assoc]

theorem tower (hp : Odd p) (t : ℕ) (c : ℤ) (m n j : ℕ) :
    Early p t c m ↔ ∃ b : ℤ, b ≡ c [ZMOD (p:ℤ)] ∧ Early (p^(j+1)) (t*p^j) b n := by
  simp only [base hp, early_iff hp]
  refine ⟨fun h => iterateUp hp h j,?_⟩
  rintro ⟨b,hc,h⟩
  have h0 := descends (dvd_pow_self p (Nat.succ_ne_zero j)) h
  have eq : (b:ZMod p)=c := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hc
  rw [test_iff,eq] at h0
  have HH := two (a:=1) hp
  rw [pow_one] at HH
  obtain ⟨hn,h2⟩ := HH
  have hu : IsUnit (c:ZMod p) := by
    have hh : Test (p^1) (t*p^j) c := by simpa only [pow_one,test_iff] using h0
    have uu := unit_of_test hp hh
    rw [pow_one] at uu
    exact uu
  rw [test_iff,← fixed hu hn h2 t 0]
  rw [← fixed hu hn h2 _ 0] at h0
  unfold Drop at h0 ⊢
  rw [pow_mul, ZMod.pow_card_pow] at h0
  exact h0

end Spectrum
