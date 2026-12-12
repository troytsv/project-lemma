import Classification

namespace Classification019
open Prime019 Transfer019 Reps019

local instance : Fact (Nat.Prime 47) := ⟨by decide⟩
local instance : Fact (Nat.Prime 67) := ⟨by decide⟩

theorem last_lower_failure :
    let A : Finset (ZMod 47) := {0,1,3,4,10,28}
    A.card = 6 ∧ ProgressionFree A ∧ (reflections A).card = 25 := by
  dsimp only
  unfold ProgressionFree
  decide +kernel

theorem last_orbit_failure :
    let A : Finset (ZMod 67) := {0,1,3,21,26,36}
    A.card = 6 ∧ ProgressionFree A ∧ (reflections A).card = 26 ∧
      ∀ i : Fin 4, ¬ HasAffineShape A (model 67 i) := by
  let xs := [0,1,3,21,26,36]
  have ht : xs ∈ reps 67 := by decide +kernel
  have hs := reps_spec (p:=67) (by decide) (by decide) ht
  have hset : ({0,1,3,21,26,36} : Finset (ZMod 67)) = pointSet 67 xs := by decide +kernel
  dsimp only
  rw [hset]
  refine ⟨hs.1,hs.2.1,hs.2.2,?_⟩
  intro i h
  have him : ∃ ys ∈ reps 67, ys ≠ xs ∧ model 67 i = pointSet 67 ys := by
    fin_cases i
    · exact ⟨[0,1,3,7,9,12],by decide +kernel,by decide +kernel,by decide +kernel⟩
    · exact ⟨[0,1,4,6,9,10],by decide +kernel,by decide +kernel,by decide +kernel⟩
    · exact ⟨[0,2,3,7,8,10],by decide +kernel,by decide +kernel,by decide +kernel⟩
    · exact ⟨[0,2,5,6,9,11],by decide +kernel,by decide +kernel,by decide +kernel⟩
  obtain ⟨ys,hy,hne,he⟩ := him
  rw [he] at h
  exact hne (reps_eq_of_affine (by decide) (by decide) hy ht h)

/-- Exact statement for an arbitrary integer cutoff, even when it is composite. -/
theorem lower_cutoff (v : Verified) (q : ℕ) :
    (∀ p : ℕ, p.Prime → q ≤ p → Minimum p 26) ↔ 47 < q := by
  constructor
  · intro h
    by_contra! hq
    have hlow := (h 47 (by decide) hq).1 _ last_lower_failure.1 last_lower_failure.2.1
    exact (by decide : ¬26 ≤ 25) (hlow.trans last_lower_failure.2.2.le)
  · intro hq p hp hle
    let _ : Fact p.Prime := ⟨hp⟩
    have h48 : 48 ≤ p := by omega
    have h53 : 53 ≤ p := by
      by_contra! hlt
      interval_cases p <;> norm_num at hp
    exact min26 v h53

theorem class_cutoff (v : Verified) (q : ℕ) :
    (∀ p : ℕ, ∀ [Fact p.Prime], q ≤ p → FourOnly p) ↔ 67 < q := by
  constructor
  · intro h
    by_contra! hq
    obtain ⟨i,hi,_⟩ := (h 67 hq _).mp
      ⟨last_orbit_failure.1,last_orbit_failure.2.1,last_orbit_failure.2.2.1⟩
    exact last_orbit_failure.2.2.2 i hi
  · intro hq p inst hle
    have hp : p.Prime := inst.out
    have h68 : 68 ≤ p := by omega
    have h71 : 71 ≤ p := by
      by_contra! hlt
      interval_cases p <;> norm_num at hp
    exact (stable v h71).2

#print axioms last_lower_failure
#print axioms last_orbit_failure
#print axioms lower_cutoff
#print axioms class_cutoff
end Classification019
