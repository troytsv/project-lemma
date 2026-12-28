module

public import Lemma040.APBand

@[expose] public section

namespace Cov.PreJoin.All
open Road Pack
set_option autoImplicit false

/-- Choose one list of charges for each listed family, before seeing x. -/
def Live (n : Nat) (rows goals : List (List Nat)) : Prop :=
  ∀ A ∈ rows, Question.legal A ∧ A.length = n ∧
    ∃ cuts : List Nat, ∀ x : Nat, Question.size4 x → x ∉ A →
      (∀ a ∈ A, Question.share x a) →
      (∃ w ∈ cuts, (∀ r ∈ A, Question.entry (low w) r ≤ Question.entry x r) ∧
        MinDual.Cert 10 1560 (x :: A) (denom w) (ys A w)) ∨
      ∃ T ∈ goals, Question.legal T ∧ T.length = n + 1 ∧ Question.same (x :: A) T

theorem useLayer {n b c src dst rows goals}
    (before : Slice n 0 b src rows) (after : Slice (n+1) 0 c dst goals)
    (step : Layer src dst) : Live n rows goals := by
  rw [← before.stream, ← after.stream]
  intro A ha
  obtain ⟨cuts, h⟩ := step A ha
  obtain ⟨legal,len⟩ := before.full.1 A ha
  refine ⟨legal,len,cuts,?_⟩
  intro x four fresh meet
  rcases h.transfer (x := x) ⟨four,fresh,meet⟩ with paid | ⟨T,mem,copy⟩
  · exact .inl paid
  obtain ⟨valid,size⟩ := after.full.1 T mem
  exact .inr ⟨T,mem,valid,size,copy⟩

/-- Arbitrary copies are transported without an assumption on their order.
    The returned certificate uses the aligned addition and the stored order. -/
def Copies (n : Nat) (rows goals : List (List Nat)) : Prop :=
  ∀ (i : Nat) (A : List Nat), rows[i]? = some A →
    ∃ cuts : List Nat, ∀ U : List Nat, Question.ordinary U → Question.same U A →
      ∀ x, Question.size4 x → x ∉ U → (∀ a ∈ U, Question.share x a) →
      (∃ f, Transport.Bij f ∧ Good A (Transport.push f x) ∧
        Transport.pull f (Transport.push f x) = x ∧ (A.map (Transport.pull f)).Perm U ∧
        ∃ w ∈ cuts, MinDual.Cert 10 1560 (Transport.push f x :: A) (denom w) (ys A w)) ∨
      ∃ (j : Nat) (T : List Nat), goals[j]? = some T ∧ Question.legal T ∧ T.length = n+1 ∧ Question.same (x :: U) T

theorem useBand {n b c src dst rows goals}
    (before : Slice n 0 b src rows) (after : Slice (n+1) 0 c dst goals)
    (all : Band src dst 0 b) : Copies n rows goals := by
  intro i A h
  have limit : i < b := by
    rw [← before.full.2.2.1]
    exact (List.getElem?_eq_some_iff.mp h).choose
  obtain ⟨B,cuts,links,s⟩ := all i (Nat.zero_le _) limit
  have eq := (before.full.2.2.2.1 i).trans h
  obtain rfl := Option.some.inj (eq.symm.trans s.source)
  refine ⟨cuts,?_⟩
  intro U ordinary same x four fresh met
  rcases s.fromCopy (x := x) before after ordinary same ⟨four,fresh,met⟩ with
    bill | ⟨j,T,_,hgoal,rest⟩
  · exact .inl bill
  · exact .inr ⟨j,T,hgoal,rest⟩

end Cov.PreJoin.All
