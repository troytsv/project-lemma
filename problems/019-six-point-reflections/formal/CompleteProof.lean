import Endpoints
import Count019

namespace Classification019
open Prime019 Transfer019 Reps019
variable {p : ℕ} [Fact p.Prime]

/-- Every prime has either no admissible set or exactly the indicated sharp minimum. -/
theorem minimum_iff (v : Verified) (m : ℕ) : Minimum p m ↔ 19 ≤ p ∧ m = value p := by
  constructor
  · rintro ⟨hl,A,hc,hf,he⟩
    have hp : 19 ≤ p := by
      by_contra! h
      have := (existsSmallIff (by omega : p ≤ 23)).mp ⟨A,hc,hf⟩
      omega
    obtain ⟨hmin,B,hB,hfree,hscore⟩ := minimum v hp
    exact ⟨hp,le_antisymm ((hl _ hB hfree).trans hscore.le) ((hmin _ hc hf).trans he.le)⟩
  · rintro ⟨hp,rfl⟩
    exact minimum v hp

def winners (q : ℕ) : List (List ℕ) :=
  if q < 19 then [] else if q = 19 then [[0,1,3,12,14,15]]
  else if q = 23 then [[0,1,3,4,11,16]] else reps q

private theorem four_get (q : ℕ) (i : Fin 4) :
    pointSet q (four.get i) = model q i := by
  fin_cases i <;> simp [four, pointSet, model, reduce, Reflection019.extremalShape]

private theorem unique_four (hp : 71 ≤ p) (A : Finset (ZMod p)) :
    (∃! i : Fin 4, HasAffineShape A (model p i)) ↔
    ∃! xs, xs ∈ four ∧ HasAffineShape A (pointSet p xs) := by
  constructor
  · rintro ⟨i,hi,hunique⟩
    refine ⟨four.get i,⟨List.get_mem _ _,by rwa [four_get]⟩,?_⟩
    rintro xs ⟨hx,ha⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
    have hj := (congrArg (fun B => HasAffineShape A B) (four_get p j)).mp ha
    exact congrArg (fun k : Fin 4 => four.get k) (hunique j hj)
  · rintro ⟨xs,⟨hx,ha⟩,_⟩
    obtain ⟨i,he⟩ := four_models p hx
    rw [he] at ha
    exact ⟨i,ha,fun _ hj => Orbits019.unique_shape (by omega : 29 ≤ p) hj ha⟩

theorem all_orbits (v : Verified) (A : Finset (ZMod p)) :
    (A.card = 6 ∧ ProgressionFree A ∧ (reflections A).card = value p) ↔
      ∃! xs, xs ∈ winners p ∧ HasAffineShape A (pointSet p xs) := by
  by_cases h : p < 19
  · simp only [winners,ite_eq_left h,List.not_mem_nil,false_and,existsUnique_false,iff_false]
    exact fun hc => (show p = 19 ∨ p = 23 from
      (existsSmallIff (by omega : p ≤ 23)).mp ⟨A,hc.1,hc.2.1⟩).elim (by omega) (by omega)
  by_cases h29 : p < 29
  · have prime : p.Prime := Fact.out
    have hh : p = 19 ∨ p = 23 := by interval_cases p <;> norm_num at prime <;> norm_num
    rcases hh with rfl | rfl
    · have hw : pointSet 19 [0,1,3,12,14,15] = winner19 := by decide +kernel
      rw [show value 19 = 18 from rfl,exact19]
      simp [winners,ExistsUnique,hw]
    · rw [show value 23 = 21 from rfl,exact23]
      simp [winners,ExistsUnique,winner23]
  have hw : winners p = reps p := by simp [winners,h,show p ≠ 19 by omega,show p ≠ 23 by omega]
  rw [hw]
  by_cases h67 : p ≤ 67
  · have hv : value p = score p := by simp [value,show p ≠ 19 by omega,show p ≠ 23 by omega]
    rw [hv]
    exact (exceptional v (by omega) h67).2 A
  have hp : 71 ≤ p := by
    have hprime : p.Prime := Fact.out
    by_contra! hlt
    interval_cases p <;> norm_num at hprime
  have hv : value p = 26 := by
    simp [value,show p ≠ 19 by omega,show p ≠ 23 by omega,after53 (by omega : 53 ≤ p)]
  rw [hv,after71 hp,← unique_four hp A]
  exact (stable v hp).2 A

/-- The filter ranges over all field subsets. -/
noncomputable def minimizers (q : ℕ) [Fact q.Prime] : Finset (Finset (ZMod q)) := by
  classical
  exact Finset.univ.filter (fun A => A.card = 6 ∧ ProgressionFree A ∧ (reflections A).card = 26)

theorem physical_mass (v : Verified) (hp : 71 ≤ p) :
    (minimizers p).card = 5*p*(p-1)/2 := by
  classical
  apply Count019.mass hp
  intro A
  simp only [minimizers, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ((stable v hp).2 A |>.mp h).exists
  · rintro ⟨i,hi⟩
    exact of_model (by omega) (i:=i) hi

#print axioms minimum_iff
#print axioms all_orbits
#print axioms physical_mass
end Classification019
