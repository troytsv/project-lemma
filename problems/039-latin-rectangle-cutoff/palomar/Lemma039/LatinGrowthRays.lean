module

public import Lemma039.LatinGrowthStage

@[expose] public section

open LatinPhase LatinSelect
namespace LatinGrowth

theorem raw_witness {m p q A : ℕ} [Fact p.Prime] {a η : ℝ}
    (s : Stage a η m p q A) :
    ∃ P : LatinGrid.Layout (height m p) (full (classes m a) p),
      rawScore P ≤ (2/3)*max (cutoff-a) 0 + η ∧
      (cutoff < a → (full (classes m a) p:ℝ)*rawScore P^256 ≤ ((2:ℝ)^96)^256) := by
  let : NeZero m := ⟨by have := s.mod_ge; omega⟩
  obtain ⟨U,ordered,_⟩ := s.data
  let : Fintype U.E := U.finite
  let : Nonempty U.E := U.ne
  let : DecidableEq U.E := U.decEq
  obtain ⟨_,_,_,_,_,_,_,_,P,_,_,_,price,_,_⟩ := ordered
  refine ⟨P,price.trans s.coefficient,fun gt => ?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (raw_real P) price 256)
    (Nat.cast_nonneg _)).trans (s.power gt)

/-- Literal projection on the original permutation array. Only the
    integer widths are rounded. No compressed board is asserted here. -/
theorem raw_heights (a : ℝ) (ha : 1/2 ≤ a) (ha1 : a < 1) (η : ℝ) (he : 0 < η) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ A : ℕ, ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
      let m := modulus M p
      let C := classes m a
      let k := height m p
      let N := full C p
      let f := forFloor k a
      let c := forCeil k a
      5 ≤ p ∧ m^96 ≤ p ∧ A < k ∧ k ≤ c ∧ c ≤ f ∧ f ≤ c+1 ∧ f ≤ N ∧ N ≤ c+half p ∧
        ⌊a*(f:ℝ)⌋₊ = k ∧ ⌈a*(c:ℝ)⌉₊ = k ∧
        (a ≤ cutoff → m^2 < C) ∧ (cutoff < a → C ≤ m^2) ∧
        ∃ X : LatinGrid.Layout k N, rawScore X ≤ (2/3)*max (cutoff-a) 0 + η ∧
          (cutoff < a → (N:ℝ)*rawScore X^256 ≤ ((2:ℝ)^96)^256) := by
  obtain ⟨M,q,hm,_,allA⟩ := growth ha ha1 he
  refine ⟨M,hm,?_⟩
  intro A
  obtain ⟨P,hP⟩ := allA A
  refine ⟨P,?_⟩
  intro p hp prime
  let : Fact p.Prime := ⟨prime⟩
  have s := hP p hp
  have w := s.widths
  exact ⟨s.field,s.large,s.late,w.le,w.order,w.gap,w.full_le,w.drop,w.floor_ok,w.ceil_ok,
    fun le => (s.copies le).1,fun gt => (s.simple gt).1,raw_witness s⟩

/-- Nonvacuity of the prime tail for any requested starting height. -/
theorem at_late_prime {a η : ℝ} (ha : 1/2 ≤ a) (ha1 : a < 1) (he : 0 < η)
    (A : ℕ) :
    ∃ p : ℕ, ∃ prime : Fact p.Prime, ∃ q m : ℕ, @Stage a η m p q A prime := by
  obtain ⟨M,q,_,_,allA⟩ := growth ha ha1 he
  obtain ⟨P,hP⟩ := allA A
  obtain ⟨p,h,prime,_,_⟩ := late_prime P A
  exact ⟨p,⟨prime⟩,q,modulus M p,@hP p h ⟨prime⟩⟩

end LatinGrowth
