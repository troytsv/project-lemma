module

public import Lemma040.PSMain
public import Lemma040.PTSpec

@[expose] public section

namespace Capacity16.Pencil7.Branch
open Pay
set_option autoImplicit false

/-- The six chosen quadruples are in class order. The two empty-class
    branches add no compulsory tests. -/
def seedHit (r i : Nat) : List Nat :=
  if r = 0 then
    match i with
    | 0 => [12295,12344,12736,15872]
    | 1 => [12295,12344,12736,24064]
    | 2 => [12295,12344,20928,24064]
    | 3 => [12295,12344,20928,28160]
    | 4 => [12295,20536,20928,24064]
    | 5 => [12295,20536,20928,28160]
    | _ => []
  else forced r

def emptyClass : Nat → List Nat
  | 6 => [12295,20487,24583]
  | 7 => [12344,20536,24632]
  | _ => []

def seedBan (r i : Nat) : List Nat :=
  if r = 0 then emptyClass i ++ forbidden 0 else forbidden r

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem triangleMasks : ∀ i : Fin 8,
    family (seedHit 0 i) = takeAt i ∧ family (emptyClass i) = omitAt i := by
  decide +kernel

/-- At a root every required test is present. Only the specified omissions
    are added to those already ruled out by the normalized record. -/
theorem enter {k v r : Nat} {B : Family} {u : Mask → Nat}
    (n : Normal k v r B u) (tri : r = 0 → Triangle B) :
    ∃ i : Nat, i < (if r = 0 then 8 else 1) ∧ family (seedHit r i) ⊆ B ∧
      (∀ m ∈ seedBan r i, cells m ∉ B) := by
  have ok : oriented r (forced r) (forbidden r) = true := orientation ⟨r,n.idx⟩
  have absent := (from_normal n ok).absent
  by_cases h : r = 0
  · subst r
    obtain ⟨i,hi,hit,ban⟩ := tri rfl
    have eqs : family (seedHit 0 i) = takeAt i ∧ family (emptyClass i) = omitAt i :=
      triangleMasks ⟨i,hi⟩
    refine ⟨i,hi,?_,?_⟩
    · rw [eqs.1]
      exact hit
    · change ∀ m ∈ emptyClass i ++ forbidden 0, cells m ∉ B
      intro m hm
      rcases List.mem_append.mp hm with left|right
      · apply ban (cells m)
        rw [← eqs.2]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,left,rfl⟩)
      · exact absent m right
  · simp only [oriented,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨0,?_,?_,?_⟩
    · simp [h]
    · rw [seedHit,ite_eq_right h,ok.1]
      exact n.must
    · rw [seedBan,ite_eq_right h]
      exact absent

end Capacity16.Pencil7.Branch
