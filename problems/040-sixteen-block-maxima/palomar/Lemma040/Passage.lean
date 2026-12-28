module

public import Lemma040.MoveSpec
public import Lemma040.Physical

@[expose] public section

namespace Moves
open Std Lean.Grind Cov

abbrev Families := List (List Nat)
abbrev Step (c : Floor) (A : List Nat) (Z : Families) :=
  Cov.Case c.inclusive c.num c.den A Z

/-- Outgoing domain and physical targets of a block. -/
structure Book (c : Floor) (n : Nat) (P Z : Families) : Prop where
  domain : ∀ r ∈ P, ∃ U, Step c r U ∧ U ⊆ Z
  shape : ∀ t ∈ Z, Question.legal t ∧ t.length = n+1

theorem singleton {c n r U} (h : Step c r U) (size : r.length = n) :
    Book c n [r] U := by
  constructor
  · intro a ha
    have eq : a = r := List.mem_singleton.mp ha
    subst a
    exact ⟨U,h,fun {_} hu => hu⟩
  intro t ht
  obtain ⟨good, len⟩ := h.2.1 t ht
  exact ⟨good, by rw [len,size]⟩

theorem Book.append {c n P Q U V} (h : Book c n P U) (g : Book c n Q V) :
    Book c n (P ++ Q) (U ++ V) := by
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with l|s
    · obtain ⟨Z, step, sub⟩ := h.domain r l
      exact ⟨Z, step, fun {_} z => List.mem_append.mpr (.inl (sub z))⟩
    obtain ⟨Z, step, sub⟩ := g.domain r s
    exact ⟨Z, step, fun {_} z => List.mem_append.mpr (.inr (sub z))⟩
  intro v hv
  rcases List.mem_append.mp hv with l|s
  · exact h.shape v l
  exact g.shape v s

/-- An index is just a hint. Every source family must equal its destination
    entry, and neither a missing address nor a shorter hint list can pass. -/
def hit (P : Families) : Families → List Nat → Bool
  | [], [] => true
  | a :: A, i :: is => P[i]? == some a && hit P A is
  | _, _ => false

theorem hit_sound {P A is} (ok : hit P A is = true) : A ⊆ P := by
  induction A generalizing is with
  | nil => exact List.nil_subset P
  | cons a A ih =>
    cases is with
    | nil => contradiction
    | cons i is =>
      simp only [hit, Bool.and_eq_true, beq_iff_eq] at ok
      intro t ht
      rcases List.mem_cons.mp ht with rfl|later
      · exact List.mem_of_getElem? ok.1
      exact ih ok.2 later

theorem erased {F : List Nat} (ok : Question.legal F) (r : Nat) :
    Question.legal (F.erase r) :=
  ⟨⟨ok.1.1.erase r,fun x hx => ok.1.2 x (List.mem_of_mem_erase hx)⟩,
    fun x hx => ok.2.1 x (List.mem_of_mem_erase hx),
    fun x hx y hy => ok.2.2 x (List.mem_of_mem_erase hx) y (List.mem_of_mem_erase hy)⟩

theorem restore {F : List Nat} {x : Nat} (ok : Question.legal F) (hx : x ∈ F) :
    Cov.Good (F.erase x) x :=
  ⟨ok.2.1 x hx,ok.1.1.not_mem_erase,fun y hy => ok.2.2 x hx y (List.mem_of_mem_erase hy)⟩

/-- Apply a checked local rule to the actual family at the erasure, with no
    assumption on the location of the erased row in its list. -/
theorem Step.restore {c B Z F x}
    (one : Step c B Z) (ok : Question.legal F) (hx : x ∈ F)
    (base : Question.same (F.erase x) B)
    {M : Type} [NatModule M] [LE M] [IsPreorder M] [OrderedAdd M] [LT M] [LawfulOrderLT M]
    {u : Nat → M} {s : M} (mass : admissible c F u s) :
    ∃ T ∈ Z, Question.same F T := by
  have pi := List.perm_cons_erase hx
  obtain ⟨nonneg,pos,bounds,floor⟩ := mass
  have reord (f : Nat → M) :
      ((x :: F.erase x).map f).sum = (F.map f).sum :=
    Cov.Transport.sum_perm (pi.symm.map f)
  have actual : ∃ T ∈ Z, Cov.Renamed (x :: F.erase x) T := by
    apply one.2.2 (F.erase x) (erased ok x).1 base x (Moves.restore ok hx) M u s
    · exact fun a ha => nonneg a (pi.mem_iff.mpr ha)
    · exact pos
    · intro r hr
      rw [reord]
      exact bounds r (pi.mem_iff.mpr hr)
    · rw [reord]
      exact floor
  obtain ⟨T,hT,same⟩ := actual
  obtain ⟨f,bd,inj,surj,left,right⟩ := same
  refine ⟨T,hT,f,bd,inj,surj,fun r hr => left r (pi.mem_iff.mp hr),?_⟩
  intro r hr
  obtain ⟨v,hv,h⟩ := right r hr
  exact ⟨v,pi.mem_iff.mpr hv,h⟩

theorem join {early late B A P Z}
    (one : Step early B A) (twoSteps : Book late (B.length+1) P Z) (covers : A ⊆ P) :
    two early late B Z := by
  refine ⟨one.1,twoSteps.shape,?_⟩
  intro F ok b hb a ha seed M _ _ _ _ _ _ u s h1 N _ _ _ _ _ _ v t h2
  obtain ⟨r,hr,rename⟩ := Step.restore one (erased ok b) ha seed h1
  obtain ⟨U,next,sub⟩ := twoSteps.domain r (covers hr)
  obtain ⟨T,hT,same⟩ := Step.restore next ok hb rename h2
  exact ⟨T,sub hT,same⟩

end Moves
