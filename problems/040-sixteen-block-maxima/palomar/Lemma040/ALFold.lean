module

public import Lemma040.Route

@[expose] public section

namespace Heavy.AllLow
set_option autoImplicit false

def Done (xs : List (List Nat)) : Prop :=
  ∀ A ∈ xs, ∃ pages, Certified A pages

theorem empty : Done [] := by
  intro A h
  cases h

theorem push {a : List Nat} {p : List (List Op)} {xs : List (List Nat)}
    (first : Certified a p) (rest : Done xs) : Done (a :: xs) := by
  intro A h
  rcases List.mem_cons.mp h with e | mem
  · subst A
    exact ⟨p,first⟩
  · exact rest A mem

theorem append {xs ys : List (List Nat)} (a : Done xs) (b : Done ys) : Done (xs ++ ys) := by
  intro A h
  exact (List.mem_append.mp h).elim (a A) (b A)

end Heavy.AllLow
