import CoveringNumber
import Mathlib.Tactic
import Std.Sat.CNF.Sat

/-! A finite slot encoding of an indexed capacity-bounded pair cover.

With p = v(v−1)/2 unordered pairs, the formula has bkp exclusive-slot clauses,
bv member-to-slot clauses, p pair-coverage clauses and 2bp witness implications.
Evaluating the formula at (v,k,b) = (40,12,15) gave 165180 clauses and 347100
literal occurrences. The equivalence below is independent of any SAT solver.
-/
namespace CoverForty.CoverCNF

open Finset Std.Sat

inductive Var (v k b : ℕ) where
  | member (i : Fin b) (x : Fin v)
  | slot (i : Fin b) (s : Fin k) (x : Fin v)
  | witness (i : Fin b) (x y : Fin v)
  deriving DecidableEq

private def pairs (v : ℕ) : List (Fin v × Fin v) :=
  (List.finRange v).flatMap fun x =>
    ((List.finRange v).filter fun y => x < y).map fun y => (x, y)

private theorem mem_pairs (p : Fin v × Fin v) : p ∈ pairs v ↔ p.1 < p.2 := by
  rcases p with ⟨x,y⟩
  simp [pairs]

private def exclusive (i : Fin b) (s : Fin k) (p : Fin v × Fin v) :
    CNF.Clause (Var v k b) :=
  .ofLiterals [(.slot i s p.1, false), (.slot i s p.2, false)]

private def assignSlot (i : Fin b) (x : Fin v) : CNF.Clause (Var v k b) :=
  .ofLiterals ((.member i x, false) :: (List.finRange k).map fun s => (.slot i s x, true))

private def pairCovered (k b : ℕ) (p : Fin v × Fin v) : CNF.Clause (Var v k b) :=
  .ofLiterals ((List.finRange b).map fun i => (.witness i p.1 p.2, true))

private def witnessMember (i : Fin b) (p : Fin v × Fin v) (x : Fin v) :
    CNF.Clause (Var v k b) :=
  .ofLiterals [(.witness i p.1 p.2, false), (.member i x, true)]

/-- Unordered distinct point pairs are represented once, in increasing point order. -/
def formula (v k b : ℕ) : CNF (Var v k b) :=
  ⟨(((List.finRange b).flatMap fun i =>
       (List.finRange k).flatMap fun s => (pairs v).map (exclusive i s)) ++
    ((List.finRange b).flatMap fun i => (List.finRange v).map (assignSlot (k := k) i)) ++
    ((pairs v).map (pairCovered k b)) ++
    ((List.finRange b).flatMap fun i =>
      (pairs v).flatMap fun p => [witnessMember (k := k) i p p.1, witnessMember i p p.2])).toArray⟩

private theorem sat_clause (a : Var v k b → Bool) (cs : List (Literal (Var v k b))) :
    CNF.Clause.Sat a (CNF.Clause.ofLiterals cs) ↔ ∃ p ∈ cs, a p.1 = p.2 := by
  simpa only [← CNF.Clause.mem_literals_iff, CNF.Clause.literals_ofLiterals] using
    (CNF.Clause.sat_iff_exists_mem_eq (a := a) (c := CNF.Clause.ofLiterals cs))

/-- Predicate presentation used to prove the two semantic directions. -/
def SlotConstraints (a : Var v k b → Bool) : Prop :=
  (∀ i s x y, x < y → a (.slot i s x) = false ∨ a (.slot i s y) = false) ∧
  (∀ i x, a (.member i x) = false ∨ ∃ s, a (.slot i s x) = true) ∧
  (∀ x y, x < y → ∃ i, a (.witness i x y) = true) ∧
  (∀ i x y, x < y → (a (.witness i x y) = false ∨ a (.member i x) = true) ∧
    (a (.witness i x y) = false ∨ a (.member i y) = true))

theorem sat_iff_slotConstraints (a : Var v k b → Bool) :
    (formula v k b).Sat a ↔ SlotConstraints a := by
  simp only [formula, CNF.sat_iff_all_mem_sat, CNF.Internal.mem_iff, List.mem_toArray,
    List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map, List.mem_finRange,
    true_implies, mem_pairs, List.forall_mem_cons, List.not_mem_nil, false_implies]
  simp [Prod.forall, exclusive, assignSlot, pairCovered, witnessMember, sat_clause, List.mem_map,
    SlotConstraints]
  tauto

theorem slotConstraints_iff_feasible (v k b : ℕ) :
    (∃ a : Var v k b → Bool, SlotConstraints a) ↔ Feasible v k b := by
  classical
  constructor
  · rintro ⟨a, exclusive, used, someWitness, supported⟩
    let B (i : Fin b) := univ.filter fun x => a (.member i x) = true
    have memB (i : Fin b) (x : Fin v) : x ∈ B i ↔ a (.member i x) = true := by simp [B]
    refine ⟨B, ?_, ?_⟩
    · intro i
      have each (x : ↥(B i)) : ∃ s, a (.slot i s x.val) = true :=
        (used i x.val).resolve_left (by simp [(memB i _).mp x.property])
      choose f hf using each
      have inj : Function.Injective f := by
        intro x y he
        apply Subtype.ext
        have hy := hf y
        rw [← he] at hy
        rcases lt_trichotomy x.val y.val with lt | eq | gt
        · exact False.elim (by simpa [hf x, hy] using exclusive i (f x) x.val y.val lt)
        · exact eq
        · exact False.elim (by simpa [hf x, hy] using exclusive i (f x) y.val x.val gt)
      simpa using Fintype.card_le_of_injective f inj
    · have increasing (x y : Fin v) (h : x < y) : ∃ i, x ∈ B i ∧ y ∈ B i := by
        obtain ⟨i, wi⟩ := someWitness x y h
        refine ⟨i, ?_⟩
        simpa [memB, wi] using (show (a (.witness i x y) = false ∨ a (.member i x) = true) ∧
          (a (.witness i x y) = false ∨ a (.member i y) = true) from supported i x y h)
      intro x y ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact increasing x y lt
      · obtain ⟨i, hy, hx⟩ := increasing y x gt
        exact ⟨i, hx, hy⟩
  · rintro ⟨B, cap, cover⟩
    let place (i : Fin b) : ↥(B i) ↪ Fin k :=
      (B i).equivFin.toEmbedding.trans (Fin.castLEEmb (cap i))
    let a : Var v k b → Bool := fun
      | .member i x => decide (x ∈ B i)
      | .slot i s x => decide (∃ h : x ∈ B i, place i ⟨x,h⟩ = s)
      | .witness i x y => decide (x ∈ B i ∧ y ∈ B i)
    refine ⟨a, ?_, ?_, ?_, ?_⟩
    · intro i s x y h
      by_contra! bad
      have hx : ∃ h : x ∈ B i, place i ⟨x,h⟩ = s := by simpa [a] using bad.1
      have hy : ∃ h : y ∈ B i, place i ⟨y,h⟩ = s := by simpa [a] using bad.2
      obtain ⟨hmemx, hplaceX⟩ := hx
      obtain ⟨hmemy, hplaceY⟩ := hy
      exact h.ne (congrArg Subtype.val ((place i).injective (hplaceX.trans hplaceY.symm)))
    · intro i x
      by_cases h : x ∈ B i
      · exact Or.inr ⟨place i ⟨x,h⟩, by simp [a, h]⟩
      · exact Or.inl (by simp [a, h])
    · intro x y h
      obtain ⟨i, hx, hy⟩ := cover x y h.ne
      exact ⟨i, by simp [a, hx, hy]⟩
    · intro i x y _
      simp [a]
      tauto

theorem feasible_iff_cnf_sat (v k b : ℕ) :
    Feasible v k b ↔ ∃ a, (formula v k b).Sat a := by
  rw [← slotConstraints_iff_feasible v k b]
  simp only [sat_iff_slotConstraints]

theorem cnf_unsat_iff_infeasible (v k b : ℕ) :
    (formula v k b).Unsat ↔ ¬Feasible v k b := by
  rw [CNF.unsat_iff_not_sat, feasible_iff_cnf_sat]
  simp

#print axioms feasible_iff_cnf_sat
#print axioms cnf_unsat_iff_infeasible

end CoverForty.CoverCNF
