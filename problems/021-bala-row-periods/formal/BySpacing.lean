import Signs
import Tower
namespace Spectrum

def At (P t u : ℕ) : Prop :=
  0 < u ∧ ∃ c : ℤ, IsUnit (c:ZMod P) ∧ Exact P t c u

def Admissible (t u : ℕ) : Prop := ∃ q, Odd q ∧ t=2*(u*q)

theorem same_spacing {p a t u : ℕ} [Fact p.Prime] [NeZero a] (hp : Odd p) :
    At (p^a) t u ↔ Admissible t u ∧ Realizes (p^a) u := by
  constructor
  · rintro ⟨hu,c,hc,H⟩
    have fail : ¬ (2*u ∣ u) := fun h => by have := Nat.le_of_dvd hu h; omega
    have ht := (physical hp t 0 c hc).mp
      ⟨u,hu,(H 0 u).1.mpr dvd_rfl,mt (H 0 u).2.mp fail⟩
    have hs := (shift_lengths hp t c hc ht).2.2
    have he : orderOf (-4:ZMod (p^a)) = u :=
      Nat.dvd_antisymm ((hs 0 u).1.mp ((H 0 u).1.mpr dvd_rfl))
        ((H 0 _).1.mp ((hs 0 _).1.mpr dvd_rfl))
    have hh := (solutions hp t c).mp ht
    rw [he] at hh
    exact ⟨hh.2.2.2,(criterion hp).mpr ⟨hh.1,hh.2.2.1,he⟩⟩
  · rintro ⟨ht,H⟩
    obtain ⟨ho,hk,he⟩ := (criterion hp).mp H
    have T : Test (p^a) t (C u) := by
      apply (solutions hp _ _).mpr
      rw [he]
      exact ⟨ho,Int.ModEq.refl _,hk,ht⟩
    have hu := unit_of_test hp T
    have hs := shift_lengths hp t _ hu T
    dsimp only at hs
    rw [he] at hs
    exact ⟨hs.2.1,C u,hu,hs.2.2⟩

theorem primeAt (t u : ℕ) (input : PrimitiveSigns u) :
    (∃ p : ℕ, p.Prime ∧ Odd p ∧ At p t u) ↔
      Admissible t u ∧ Odd u ∧ u ≠ 3 ∧ u ≠ 5 := by
  rw [← overPrimes u input]
  have h (p : ℕ) (pp : p.Prime) (hp : Odd p) :
      At p t u ↔ Admissible t u ∧ Realizes p u := by
    let : Fact p.Prime := ⟨pp⟩
    simpa using same_spacing (t:=t) (u:=u) (a:=1) hp
  constructor
  · rintro ⟨p,pp,hp,H⟩
    obtain ⟨ht,hr⟩ := (h p pp hp).mp H
    exact ⟨ht,p,pp,hp,hr⟩
  · rintro ⟨ht,p,pp,hp,hr⟩
    exact ⟨p,pp,hp,(h p pp hp).mpr ⟨ht,hr⟩⟩

theorem powerAt (t u : ℕ) (input : PrimitiveSigns u) :
    (∃ p a : ℕ, p.Prime ∧ Odd p ∧ 0 < a ∧ At (p^a) t u) ↔
      Admissible t u ∧ Odd u ∧ u ≠ 3 := by
  rw [← overPowers u input]
  constructor
  · rintro ⟨p,a,pp,hp,ha,H⟩
    let : Fact p.Prime := ⟨pp⟩
    let : NeZero a := ⟨ha.ne'⟩
    obtain ⟨ht,hr⟩ := (same_spacing hp).mp H
    exact ⟨ht,p,a,pp,hp,ha,hr⟩
  · rintro ⟨ht,p,a,pp,hp,ha,hr⟩
    let : Fact p.Prime := ⟨pp⟩
    let : NeZero a := ⟨ha.ne'⟩
    exact ⟨p,a,pp,hp,ha,(same_spacing hp).mpr ⟨ht,hr⟩⟩

theorem unique {p a : ℕ} [Fact p.Prime] [NeZero a] (hp : Odd p)
    {s t m n : ℕ} {b c : ℤ} (hb : Early (p^a) s b m) (hc : Early (p^a) t c n) :
    b ≡ c [ZMOD (↑(p^a : ℕ) : ℤ)] := by
  have h (u x l) (h : Early (p^a) u x l) :=
    ((solutions hp u x).mp ((early_iff hp _ _ _).mp h)).2.1
  exact (h _ _ _ hb).trans (h _ _ _ hc).symm

#print axioms same_spacing
#print axioms primeAt
#print axioms powerAt
#print axioms unique
end Spectrum
