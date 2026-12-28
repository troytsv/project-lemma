module

public import Lemma040.PJStep

@[expose] public section

namespace Cov.PreJoin.All
open Road
set_option autoImplicit false

/-- One half-open interval of consecutive physical addresses. -/
def Band (src dst : Tree) (lo hi : Nat) : Prop :=
  ∀ i : Nat, lo ≤ i → i < hi → ∃ A cuts links, Selected src dst i A cuts links

theorem single {src dst i A cuts links} (step : Selected src dst i A cuts links) :
    Band src dst i (i+1) := by
  intro j lo hi
  have h : j = i := by omega
  subst j
  exact ⟨_,_,_,step⟩

theorem splice {src dst a b c} (left : Band src dst a b) (right : Band src dst b c) :
    Band src dst a c := by
  intro i lo hi
  by_cases h : i < b
  · exact left i lo h
  · exact right i (by omega) hi

theorem layer {src dst n hi lines} (index : Slice n 0 hi src lines)
    (all : Band src dst 0 hi) : Layer src dst := by
  intro A ha
  obtain ⟨_,i,lo,hi',hit⟩ := Tree.readback index.valid A ha
  obtain ⟨B,cuts,links,s⟩ := all i lo hi'
  obtain rfl := Option.some.inj (hit.symm.trans s.source)
  exact ⟨cuts,s.paid⟩

end Cov.PreJoin.All
