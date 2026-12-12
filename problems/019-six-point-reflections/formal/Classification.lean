import FiniteSound
import IntegerResult
import Orbits019
import VerifyReps019
import PrimeSmall

namespace Classification019
open Prime019 Transfer019 Reps019
variable {p : ℕ} [Fact p.Prime]

def Verified : Prop := ∀ q : ℕ, q.Prime → 29 ≤ q → q ≤ 216 → Scan019.Checked q

def Minimum (q m : ℕ) : Prop :=
  (∀ A : Finset (ZMod q), A.card = 6 → ProgressionFree A → m ≤ (reflections A).card) ∧
  (∃ A : Finset (ZMod q), A.card = 6 ∧ ProgressionFree A ∧ (reflections A).card = m)

def FourOnly (q : ℕ) [Fact q.Prime] : Prop :=
  ∀ A : Finset (ZMod q), (A.card = 6 ∧ ProgressionFree A ∧ (reflections A).card = 26) ↔
    ∃! i : Fin 4, HasAffineShape A (model q i)

theorem four_models (q : ℕ) {xs : List ℕ} (h : xs ∈ four) :
    ∃ i : Fin 4, pointSet q xs = model q i := by
  simp only [four,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨0,by simp [pointSet,model,reduce,Reflection019.extremalShape]⟩
  · exact ⟨1,by simp [pointSet,model,reduce,Reflection019.extremalShape]⟩
  · exact ⟨2,by simp [pointSet,model,reduce,Reflection019.extremalShape]⟩
  · exact ⟨3,by simp [pointSet,model,reduce,Reflection019.extremalShape]⟩

theorem after53 {q : ℕ} (h : 53 ≤ q) : score q = 26 := by
  unfold score
  split <;> first | rfl | omega

theorem after71 {q : ℕ} (h : 71 ≤ q) : reps q = four := by
  unfold reps
  split <;> first | rfl | omega

/-- The physical lower bound and unique equality class for each exceptional prime. -/
theorem exceptional (v : Verified) (lo : 29 ≤ p) (hi : p ≤ 67) :
    Minimum p (score p) ∧ ∀ A : Finset (ZMod p),
      (A.card = 6 ∧ ProgressionFree A ∧ (reflections A).card = score p) ↔
        ∃! xs : List ℕ, xs ∈ reps p ∧ HasAffineShape A (pointSet p xs) := by
  have hv := v p Fact.out lo (by omega)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro A hc hf
    by_contra! h
    obtain ⟨xs,hx,ha⟩ := Scan019.complete lo hv hc hf h.le
    exact h.ne (affine_reps_spec lo hi hx ha).2.2
  · obtain ⟨xs,hx⟩ := reps_exists lo hi
    exact ⟨_,reps_spec lo hi hx⟩
  · intro A
    constructor
    · rintro ⟨hc,hf,hs⟩
      obtain ⟨xs,hx,ha⟩ := Scan019.complete lo hv hc hf hs.le
      exact ⟨xs,⟨hx,ha⟩,fun ys hy => reps_eq_of_common_shape lo hi hy.1 hx hy.2 ha⟩
    · rintro ⟨xs,⟨hx,ha⟩,_⟩
      exact affine_reps_spec lo hi hx ha

theorem stable (v : Verified) (hp : 71 ≤ p) : Minimum p 26 ∧ FourOnly p := by
  have sound (A : Finset (ZMod p)) (hc : A.card = 6) (hf : ProgressionFree A)
      (hs : (reflections A).card ≤ 26) : ∃ i : Fin 4, HasAffineShape A (model p i) := by
    by_cases hl : 216 < p
    · exact large_sound hl hc hf hs
    have hv := v p Fact.out (by omega) (by omega)
    obtain ⟨xs,hx,ha⟩ := Scan019.complete (by omega) hv hc hf
      (by rw [after53 (by omega : 53 ≤ p)]; exact hs)
    rw [after71 hp] at hx
    obtain ⟨i,hi⟩ := four_models p hx
    exact ⟨i,hi ▸ ha⟩
  have h36 : 36 < p := by omega
  refine ⟨⟨?_,⟨model p 0,model_spec h36 0⟩⟩,?_⟩
  · intro A hc hf
    by_contra! h
    obtain ⟨i,hi⟩ := sound A hc hf h.le
    exact h.ne (of_model h36 hi).2.2
  · intro A
    constructor
    · rintro ⟨hc,hf,hs⟩
      obtain ⟨i,hi⟩ := sound A hc hf hs.le
      refine ⟨i,hi,fun j hj => ?_⟩
      exact Orbits019.unique_shape (by omega : 29 ≤ p) hj hi
    · rintro ⟨i,hi,_⟩
      exact of_model h36 hi

/-- The minimum changes at 19, 23 and the exceptional primes up to 47. -/
def value (q : ℕ) : ℕ := if q = 19 then 18 else if q = 23 then 21 else score q

theorem minimum (v : Verified) (hp : 19 ≤ p) : Minimum p (value p) := by
  have prime : p.Prime := Fact.out
  by_cases h : p < 29
  · have hcases : p = 19 ∨ p = 23 := by
      interval_cases p <;> norm_num at prime <;> norm_num
    rcases hcases with rfl | rfl
    · exact ⟨fun A hc hf => (complete19 A hc hf).1.ge,⟨winner19,winner19_spec⟩⟩
    · exact ⟨fun A hc hf => (complete23 A hc hf).1,⟨winner23,winner23_spec⟩⟩
  simp only [value,ite_eq_right (by omega : p ≠ 19),ite_eq_right (by omega : p ≠ 23)]
  by_cases hi : p ≤ 67
  · exact (exceptional v (by omega) hi).1
  have h71 : 71 ≤ p := by
    by_contra! hlt
    interval_cases p <;> norm_num at prime
  rw [after53 (by omega : 53 ≤ p)]
  exact (stable v h71).1

theorem min26 (v : Verified) (hp : 53 ≤ p) : Minimum p 26 := by
  have h := minimum v (by omega : 19 ≤ p)
  simpa [value,show p ≠ 19 by omega, show p ≠ 23 by omega, after53 hp] using h

#print axioms exceptional
#print axioms stable
#print axioms minimum
end Classification019
