module

public import Lemma040.Meaning

@[expose] public section

namespace Heavy
open Column
set_option autoImplicit false

/-- Every successful instruction has its own extensional conclusion. This
statement does not presume the impossibility of any weighted counterexample. -/
def LocalFact (F : List Nat) (s : Frame) : Op → Prop
  | .enter x => canOpen F s x = true
  | .bundle J y q =>
      GroupDetail F s J y q ∧
      PriceFacts F s.fours (unionBits J :: s.need F) (y :: s.taken F)
        q (3 - s.fours.length) (q.d - q.value y) ∧
      ∀ xs, Further F s xs → (∃ a ∈ xs, a ∈ J) → Covered F s q xs
  | .image p src => Transport F s p src
  | .pay q =>
      PriceFacts F s.fours (s.need F) (s.taken F) q (4 - s.fours.length) 0 ∧
      ∀ xs, Further F s xs → Covered F s q xs
  | .exit k p =>
      Set.BijOn (fun i : Nat => p[i]?.getD 16) (Finset.range 16) (Finset.range 16) ∧
      Copies p (F ++ s.fours) k.model ∧
      (k ≠ Kind.eight → ∀ xs, Further F s xs → xs = [])

theorem take_step (F : List Nat) (s : Frame) (ss : List Frame) (op : Op)
    (out : List Frame) (h : step F op (s :: ss) = some out) : LocalFact F s op := by
  cases op with
  | enter x =>
    by_cases ok : canOpen F s x = true
    · exact ok
    · simp [step,ok] at h
  | bundle J y q =>
    by_cases ok : groupQuote F s J y q = true
    · exact ⟨group_detail _ _ _ _ _ ok,group_charge _ _ _ _ _ ok⟩
    · simp [step,ok] at h
  | image p xs =>
    apply transport
    by_contra bad
    simp [step,bad] at h
  | pay q =>
    apply complete_charge
    by_contra bad
    simp [step,bad] at h
  | exit k p =>
    apply exit_copy
    by_contra bad
    simp [step,bad] at h

theorem compose (F : List Nat) (left right : List Op) (s : List Frame) :
    run F (left ++ right) s = (run F left s).bind (run F right) := by
  induction left generalizing s with
  | nil => rfl
  | cons op ops ih =>
    rw [List.cons_append, run, run]
    cases step F op s with
    | none => rfl
    | some t => exact ih t

theorem chain (F : List Nat) (pages : List (List Op)) (s : List Frame)
    (h : Linked F pages s) : run F pages.flatten s = some [] := by
  induction h with
  | nil => rfl
  | more head _ ih =>
    rw [List.flatten_cons, compose, head]
    exact ih

structure Checked (F : List Nat) (pages : List (List Op)) : Prop where
  root : F.length = 6 ∧ shape F = true
  closed : run F pages.flatten [initial] = some []
  every : ∀ before op after, pages.flatten = before ++ op :: after →
    ∃ s ss, run F before [initial] = some (s :: ss) ∧ LocalFact F s op

theorem sound (F : List Nat) (pages : List (List Op)) (h : Certified F pages) :
    Checked F pages := by
  have closed := chain F pages [initial] h.2
  obtain ⟨len,sh⟩ := unpackAnd h.1
  refine ⟨⟨eq_of_beq len,sh⟩,closed,?_⟩
  intro before op after eq
  rw [eq, compose] at closed
  cases pre : run F before [initial] with
  | none => rw [pre] at closed; contradiction
  | some stack =>
    rw [pre] at closed
    change run F (op :: after) stack = some [] at closed
    rw [run] at closed
    cases stack with
    | nil => simp [step] at closed
    | cons s ss =>
      refine ⟨s,ss,rfl,?_⟩
      cases st : step F op (s :: ss) with
      | none => rw [st] at closed; contradiction
      | some t => exact take_step F s ss op t st

end Heavy
