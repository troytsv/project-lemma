module

public import Lemma040.HSMask

@[expose] public section

namespace Heavy.HighSuffix
open Column (half cost count intersects)
set_option autoImplicit false

/-- Test the marked prices before computing the packed transversal test. -/
def cheap (A p : List Nat) (b g : Nat) : Bool :=
  (p.length == 16 && p.sum < half && b ≤ half) &&
  (1440 * p.sum < 4920 * b + 1968 * g &&
    A.all (fun x => decide (b + g ≤ cost p x)) &&
    A.length * b + 11 * g ≤ (A.map (cost p)).sum)

def check (A p : List Nat) (b g : Nat) : Bool :=
  cheap A p b g && paidBits A [] p b b []

/-- The caller supplies distinctness and shape of the marked prefix.
The base applies even to unchosen fours and proper supersets. -/
structure Facts (A p : List Nat) (b g : Nat) : Prop where
  len : p.length = 16
  base : ∀ x < 2^16, 4 ≤ count x → (∀ a ∈ A, intersects x a) → b ≤ cost p x
  listed : ∀ x ∈ A, b + g ≤ cost p x
  credit : A.length * b + 11 * g ≤ (A.map (cost p)).sum
  strict : 1440 * p.sum < 4920 * b + 1968 * g

theorem sound (A p : List Nat) (b g : Nat) (ok : check A p b g = true) :
    Facts A p b g := by
  simp only [check, cheap, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨len,small⟩,bound⟩,⟨⟨strict,listed⟩,credit⟩⟩,bits⟩ := ok
  refine ⟨len,?_,listed,credit,strict⟩
  intro x hx sz hits
  have pay := paidBits_sound A [] p b b [] len small bound bound bits x hx hits (by simp)
  by_cases four : count x = 4
  · exact pay.2 four (by simp)
  · exact pay.1 (by omega)

end Heavy.HighSuffix
