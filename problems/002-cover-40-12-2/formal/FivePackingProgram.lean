import FivePackingSplit

namespace CoverForty.FivePacking
open Finset SmallCore Incidence BranchPrice PackingSearch

structure Bounds where
  chosen : List Nat
  live : List Nat
deriving DecidableEq

inductive LastRule where
  | count
  | color (bins : List Bin)
  | split (pick : Nat) (moves : List (Nat × Nat)) (left right : Nat)

structure Instruction where
  kept : List Nat
  drops : List (Nat × Conflict)
  last : LastRule

def Instruction.Valid (action : Nat → Action) (state : Nat → Bounds) (i : Nat) (node : Instruction) : Prop :=
  let s := state i
  validatedPrune s.chosen s.live node.kept node.drops ∧
  match node.last with
  | .count => s.chosen.length + node.kept.length < 10
  | .color bins => (∀ x ∈ node.kept, ∃ b ∈ bins, x ∈ b.points) ∧
      s.chosen.length + bins.length < 10 ∧ ∀ b ∈ bins, b.Valid s.chosen
  | .split pick moves l r =>
    l < i ∧ r < i ∧ (state l).chosen = s.chosen ∧ (state r).chosen = pick :: s.chosen ∧
    (∀ m ∈ node.kept, m ∈ (state l).live ∨ m ∈ moves.map Prod.fst) ∧
    (∀ m ∈ node.kept, m = pick ∨ m ∈ (state r).live) ∧
    validMoves s.chosen node.kept pick (moves.map fun p => (p.1,action p.2))

instance (action : Nat → Action) (state : Nat → Bounds) (i : Nat) (node : Instruction) :
    Decidable (node.Valid action state i) := by
  unfold Instruction.Valid
  cases node.last <;> infer_instance

theorem program_sound {n : Nat} (action : Nat → Action) (state : Nat → Bounds)
    (code : Nat → Instruction) (checked : ∀ i < n, (code i).Valid action state i) :
    ∀ i < n, ¬ State (state i).chosen (state i).live := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro small possible
    obtain ⟨shrink,rule⟩ := checked i small
    have current := trim shrink possible
    cases ruleType : (code i).last with
    | count =>
      rw [ruleType] at rule
      exact count_leaf rule current
    | color bins =>
      rw [ruleType] at rule
      exact color_leaf bins rule.1 rule.2.1 rule.2.2 current
    | split pick moves l r =>
      rw [ruleType] at rule
      obtain ⟨li,ri,ls,rs,left,right,transport⟩ := rule
      have negative (m : Nat) (hm : m ∈ (code i).kept) : m ∈ (state l).live ∨
          m ∈ (moves.map fun p => (p.1,action p.2)).map Prod.fst := by simpa using left m hm
      rcases split_state transport negative right current with a | b
      · exact ih l li (li.trans small) (ls.symm ▸ a)
      · exact ih r ri (ri.trans small) (rs.symm ▸ b)

#print axioms program_sound
end CoverForty.FivePacking
