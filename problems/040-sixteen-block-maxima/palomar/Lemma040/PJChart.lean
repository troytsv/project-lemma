module

public import Lemma040.PJOrder

@[expose] public section

namespace Cov.PreJoin
open Road

/-- A slice of the actual line stream, including both its physical entries
    and its zero-based addresses. The interval is half-open. -/
structure Slice (n lo hi : Nat) (s : Tree) (lines : List (List Nat)) : Prop where
  valid : Tree.audit n s lo hi = true
  address : aligned lo s = true
  balance : s.halves = true
  width : s.count = hi - lo
  stream : s.rows = lines

def inspect (n lo hi : Nat) (s : Tree) (lines : List (List Nat)) : Bool :=
  Tree.audit n s lo hi && (aligned lo s && (s.halves &&
    (decide (s.count = hi - lo) && (s.rows == lines))))

theorem checked {n lo hi s lines} (h : inspect n lo hi s lines = true) :
    Slice n lo hi s lines := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

theorem fuse {n lo mid hi l r xs ys}
    (a : Slice n lo mid l xs) (b : Slice n mid hi r ys)
    (shape : (lo < mid ∧ mid < hi) ∧ mid - lo ≤ hi - mid ∧ hi - mid ≤ mid - lo + 1) :
    Slice n lo hi (.fork mid l r) (xs ++ ys) := by
  refine ⟨Tree.branch a.valid b.valid shape.1, aligned_fork ?_ a.address b.address,
    ?_, ?_, ?_⟩
  · rw [a.width]
    omega
  · simp only [Tree.halves, Bool.and_eq_true, decide_eq_true_eq, a.width, b.width]
    exact ⟨⟨a.balance, b.balance⟩, shape.2⟩
  · rw [Tree.count, a.width, b.width]
    omega
  · rw [Tree.rows, a.stream, b.stream]

theorem Slice.read {n lo hi s lines} (a : Slice n lo hi s lines) (i : Nat) :
    s.find (lo+i) = lines[i]? :=
  (seek a.address i).trans (congrArg (fun z : List (List Nat) => z[i]?) a.stream)

theorem Slice.full {n hi s lines} (a : Slice n 0 hi s lines) :
    s.ready n ∧ s.rows = lines ∧ lines.length = hi ∧
    (∀ i, s.find i = lines[i]?) ∧ s.halves = true := by
  refine ⟨Tree.shape a.valid, a.stream, ?_, ?_, a.balance⟩
  · rw [← a.stream, Tree.length, a.width, Nat.sub_zero]
  intro i
  simpa only [Nat.zero_add] using a.read i

theorem Slice.fetch {n hi s lines i t} (a : Slice n 0 hi s lines)
    (hit : s.find i = some t) :
    Question.legal t ∧ t.length = n ∧ lines[i]? = some t ∧ t ∈ s.rows := by
  have mem := Tree.member hit
  obtain ⟨valid,len⟩ := a.full.1 t mem
  exact ⟨valid,len,(a.full.2.2.2.1 i).symm.trans hit,mem⟩

end Cov.PreJoin
