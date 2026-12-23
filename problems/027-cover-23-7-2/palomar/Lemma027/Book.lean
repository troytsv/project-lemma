module

public import Lemma027.Fees

@[expose] public section

namespace SmallSeven.Machine
abbrev Arc := Nat × Nat × Nat

inductive Stop : Nat → Nat → Prop where
| few (n w : Nat) (h : n < 10) : Stop n w
| many (n w : Nat) (ps : List Nat) (vs : List (Nat × Price)) (v : Price)
    (age : 10 ≤ n) (h : finish n w ps vs v = true) : Stop n w

inductive Dead : Nat → Nat → Prop where
| make (n w : Nat) (cs : List Arc) (h : check n w cs = true) (s : Stop n w)
    (ch : ∀ x ∈ cs, Dead (n+1) x.2.2) : Dead n w

abbrev Branch (n : Nat) (cs : List Arc) := ∀ x ∈ cs, Dead (n+1) x.2.2

theorem nil {n : Nat} : Branch n [] := by intro x h; cases h

theorem more {n : Nat} {x : Arc} {xs : List Arc} (first : Dead (n+1) x.2.2)
    (rest : Branch n xs) : Branch n (x :: xs) := by
  intro y h
  rcases List.mem_cons.mp h with rfl | hy
  · exact first
  exact rest y hy

end SmallSeven.Machine
