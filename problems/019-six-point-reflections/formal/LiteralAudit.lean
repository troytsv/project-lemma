import PrimeReflections

namespace LiteralAudit019
open Finset

/-- Literal field coordinates, without using integer reductions or the generator. -/
def form (p : ℕ) (i : Fin 4) : Finset (ZMod p) :=
  ![({0,1,3,7,9,12} : Finset (ZMod p)), {0,1,4,6,9,10},
    {0,2,3,7,8,10}, {0,2,5,6,9,11}] i

def target (p : ℕ) :=
  if p = 19 then 18 else if p = 23 ∨ p = 31 then 21
  else if p = 29 then 23 else if p = 37 then 24
  else if p = 41 ∨ p = 43 ∨ p = 47 then 25 else 26

theorem target_eq (p : ℕ) : target p = Classification019.value p := by
  by_cases h : p ≤ 47
  · interval_cases p <;> decide +kernel
  have hs : Reps019.score p = 26 := by
    unfold Reps019.score
    split <;> first | rfl | omega
  unfold target Classification019.value
  rw [hs]
  split_ifs <;> omega

theorem raw_minimum (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ((∀ A : Finset (ZMod p), A.card = 6 →
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+c = 2*b → a=b) →
        m ≤ ((A ×ˢ A).image (fun u => 2*u.1-u.2)).card) ∧
     (∃ A : Finset (ZMod p), A.card = 6 ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+c = 2*b → a=b) ∧
        ((A ×ˢ A).image (fun u => 2*u.1-u.2)).card = m)) ↔
      19 ≤ p ∧ m = target p := by
  rw [target_eq]
  exact PrimeReflections.sharp m

theorem raw_four (p : ℕ) [Fact p.Prime] (hp : 71 ≤ p) (A : Finset (ZMod p)) :
    (A.card = 6 ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+c = 2*b → a=b) ∧
      ((A ×ˢ A).image (fun u => 2*u.1-u.2)).card = 26) ↔
    ∃! i : Fin 4, ∃ t d : ZMod p, d ≠ 0 ∧ A = (form p i).image (fun x => t+d*x) := by
  have eq : form p = Transfer019.model p := by
    funext i
    fin_cases i <;>
      simp [form,Transfer019.model,Transfer019.reduce,Reflection019.extremalShape]
  rw [eq]
  exact PrimeReflections.four_classes hp A

theorem raw_mass (p : ℕ) [Fact p.Prime] (hp : 71 ≤ p)
    (S : Finset (Finset (ZMod p)))
    (hs : ∀ A, A ∈ S ↔ A.card = 6 ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+c = 2*b → a=b) ∧
      ((A ×ˢ A).image (fun u => 2*u.1-u.2)).card = 26) :
    S.card = 5*p*(p-1)/2 := by
  classical
  have he : S = Classification019.minimizers p := by
    ext A
    simp only [Classification019.minimizers,mem_filter,mem_univ,true_and]
    exact hs A
  rw [he]
  exact PrimeReflections.labelled hp

local instance : Fact (Nat.Prime 71) := ⟨by decide⟩

theorem at71 : (Classification019.minimizers 71).card = 12425 :=
  PrimeReflections.labelled (by decide : 71 ≤ 71)

theorem exception_counts :
    ([19,23,29,31,37,41,43,47,53,59,61,67,71] : List ℕ).map
      (fun p => (Classification019.winners p).length) = [1,1,4,1,2,6,4,3,8,6,5,5,4] := by
  decide +kernel

#print axioms raw_minimum
#print axioms raw_four
#print axioms raw_mass
#print axioms at71
#print axioms exception_counts
end LiteralAudit019
