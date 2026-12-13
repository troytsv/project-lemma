import Exceptions
namespace Spectrum

theorem select_sign {u : ℕ} (ho : Odd u) :
    K u = 2^u + 1 + 2^((u+1)/2) ∨ K u = 2^u + 1 - 2^((u+1)/2) := by
  let k := u/4
  have h : ((-4:ℤ)^k)^2 = 2^(4*k) := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, pow_mul]
    norm_num
  have half : (4:ℤ)^k = 2^(2*k) := by rw [pow_mul]; norm_num
  have s : (-4:ℤ)^k = 2^(2*k) ∨ (-4:ℤ)^k = -2^(2*k) := by
    rw [← half]
    rcases Nat.even_or_odd k with e|o
    · exact Or.inl (e.neg_pow _)
    · exact Or.inr (o.neg_pow _)
  obtain ⟨j,hj⟩ := ho
  unfold K
  dsimp only
  rw [show u/4=k from rfl,h]
  by_cases a : u%4 = 1
  · rw [ite_eq_left a,show (u+1)/2 = 2*k+1 by dsimp [k]; omega,
        show u = 4*k+1 by dsimp [k]; omega,pow_succ,pow_succ]
    rcases s with e|e
    · left; rw [e]; ring
    · right; rw [e]; ring
  · rw [ite_eq_right a,show (u+1)/2 = 2*k+2 by dsimp [k]; omega,
        show u = 4*k+3 by dsimp [k]; omega,pow_add, pow_add]
    rcases s with e|e
    · right; rw [e]; ring
    · left; rw [e]; ring

/-- The supplied input is the two signs of Grechkoseeva's Theorem 2 at this index. -/
def PrimitiveSigns (u : ℕ) : Prop :=
  5 < u → Odd u → ∀ M : ℤ,
  (M = 2^u + 1 + 2^((u+1)/2) ∨ M = 2^u + 1 - 2^((u+1)/2)) →
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ (p:ℤ) ∣ M ∧ orderOf (2:ZMod p) = 4*u

theorem overPrimes (u : ℕ) (given : PrimitiveSigns u) :
    (∃ p : ℕ, p.Prime ∧ Odd p ∧ Realizes p u) ↔ Odd u ∧ u ≠ 3 ∧ u ≠ 5 := by
  constructor
  · rintro ⟨p,pp,hp,h⟩
    let : Fact p.Prime := ⟨pp⟩
    have H : Realizes (p^1) u := by simpa using h
    refine ⟨((criterion hp).mp H).1,?_,?_⟩
    · rintro rfl
      exact miss_three hp H
    · rintro rfl
      exact miss_five hp h
  · rintro ⟨ho,hn,hf⟩
    by_cases b : 5 < u
    · obtain ⟨p,pp,hp,hk,he⟩ := given b ho _ (select_sign ho)
      let : Fact p.Prime := ⟨pp⟩
      obtain ⟨hu,h⟩ := primitive (a:=1) hp ho (by simpa using hk) (by rw [pow_one]; exact he)
      rw [pow_one] at hu h
      have : 0<u := by omega
      exact ⟨p,pp,hp,this,2*u,C u,by omega,hu,h⟩
    · obtain ⟨j,hj⟩ := ho
      rw [show u=1 by omega]
      exact ⟨5,by decide,by decide,one⟩

theorem overPowers (u : ℕ) (given : PrimitiveSigns u) :
    (∃ p a : ℕ, p.Prime ∧ Odd p ∧ 0 < a ∧ Realizes (p^a) u) ↔ Odd u ∧ u ≠ 3 := by
  constructor
  · rintro ⟨p,a,pp,hp,ha,h⟩
    let : Fact p.Prime := ⟨pp⟩
    let : NeZero a := ⟨ha.ne'⟩
    refine ⟨((criterion hp).mp h).1,?_⟩
    rintro rfl
    exact miss_three hp h
  · rintro ⟨ho,hn⟩
    by_cases h : u=5
    · subst u
      exact ⟨5,2,by decide,by decide,by decide,five⟩
    obtain ⟨p,pp,hp,h⟩ := (overPrimes u given).mpr ⟨ho,hn,h⟩
    exact ⟨p,1,pp,hp,by decide,by simpa using h⟩

#print axioms select_sign
#print axioms overPrimes
#print axioms overPowers
end Spectrum
