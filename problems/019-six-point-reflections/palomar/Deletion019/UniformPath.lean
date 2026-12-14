module

public import Deletion019.PathCount
public import Deletion019.Same
public import Deletion019.Mixed
public import Deletion019.PhysicalE

@[expose] public section

namespace Score27Path
open Modular019
variable {K : Type*} [CommRing K] [DecidableEq K] {A : Finset K}

/-- The shared pair need not be disjoint from an unrelated third pair.
    Only the two match witnesses and progression-freeness are used here. -/
theorem of_matches [IsDomain K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (hc : A.card = 6) (hf : ProgressionFree A)
    {r s : K} (hne : r ≠ s) {i j : Bool} {a b c d u v : K}
    (h : Match A i r a b c d) (k : Match A j s a b u v) :
    FormA A ∨ FormB A ∨ FormC A ∨ FormD A ∨ FormE A := by
  cases i <;> cases j
  · exact .inl (long_middle h2 hc hf hne h k)
  · exact .inr (.inr (mixed h3 h5 hc h k))
  · exact .inr (.inr (mixed h3 h5 hc k h))
  · exact .inr (.inl (short_middle hc hf hne h k))

theorem uniform_path [IsDomain K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (hc : A.card = 6) (hf : ProgressionFree A) (hs : (reflections A).card ≤ 27)
    (hd : ∀ z ∈ A, 22 ≤ (reflections (A.erase z)).card) :
    FormA A ∨ FormB A ∨ FormC A ∨ FormD A ∨ FormE A := by
  obtain ⟨r,s,hne,i,j,a,b,c,d,u,v,h,k⟩ := path_count hc hf hs hd
  exact of_matches h2 h3 h5 hc hf hne h k

private theorem reduce_four
    (hd : ∀ z ∈ A, 22 ≤ (reflections (A.erase z)).card)
    (forms : FormA A ∨ FormB A ∨ FormC A ∨ FormD A ∨ FormE A)
    (del : FormE A → ∃ z ∈ A, (reflections (A.erase z)).card ≤ 21) :
    (FormA A ∨ FormB A ∨ FormC A ∨ FormD A) ∧ ¬FormE A := by
  have h : ¬ FormE A := by
    intro e
    obtain ⟨z,hz,hle⟩ := del e
    exact (hd z hz).not_gt (Nat.lt_succ_of_le hle)
  refine ⟨?_,h⟩
  simpa only [h,or_false] using forms

theorem prime_four (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p))
    (hc : S.card = 6) (hf : ProgressionFree S) (hs : (reflections S).card ≤ 27)
    (hd : ∀ z ∈ S, 22 ≤ (reflections (S.erase z)).card) :
    29 ≤ p ∧ (FormA S ∨ FormB S ∨ FormC S ∨ FormD S) ∧ ¬FormE S := by
  have hp : 29 ≤ p := by
    by_contra! lt
    obtain ⟨z,hz,hle⟩ := Score27Pilot.small_prime p lt S hc hf hs
    exact (hd z hz).not_gt (Nat.lt_succ_of_le hle)
  have nz (n : ℕ) (hn : 0 < n) (hn' : n < p) : (n : ZMod p) ≠ 0 := by
    intro he
    exact (Nat.not_le.mpr hn') (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff (ZMod p) p n).mp he))
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using nz 2 (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using nz 3 (by decide) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by simpa using nz 5 (by decide) (by omega)
  refine ⟨hp,reduce_four hd (uniform_path h2 h3 h5 hc hf hs hd) ?_⟩
  rintro ⟨z,t,x,y,_,h⟩
  exact Score27Pilot.E.prime_chartE p S z t x y h hc hf hs

theorem integer_four (S : Finset ℤ)
    (hc : S.card = 6) (hf : ProgressionFree S) (hs : (reflections S).card ≤ 27)
    (hd : ∀ z ∈ S, 22 ≤ (reflections (S.erase z)).card) :
    (FormA S ∨ FormB S ∨ FormC S ∨ FormD S) ∧ ¬FormE S := by
  refine reduce_four hd (uniform_path (by norm_num) (by norm_num) (by norm_num) hc hf hs hd) ?_
  rintro ⟨z,t,x,y,_,h⟩
  exact Score27Pilot.E.integer_chartE S z t x y h hc hf hs

#print axioms uniform_path
#print axioms prime_four
#print axioms integer_four

end Score27Path
