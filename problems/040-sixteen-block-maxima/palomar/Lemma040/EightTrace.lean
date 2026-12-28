module

public import Lemma040.EightLinks
public import Lemma040.EightNeed

@[expose] public section

namespace Eight
open Column
set_option autoImplicit false

/-- Price generation and link order are outside the contract. Direct prices
must cover all their obligations without using a predecessor. -/
def Step (B : List Pos) (s : Pos) : Prop :=
  ∃ f, Eight.shape s f = true ∧ ∀ x, Need s f x →
    s.tag < 10 ∧ ∃ t ∈ B, ∃ p, Target s x p t

def pass (B : List Pos) (s : Pos) (f : Fee) (W : List Nat) : Bool :=
  Eight.shape s f && (decide (s.tag < 10) || W.isEmpty) &&
  fills s B W (demand s f)

theorem via {B : List Pos} {s : Pos} (f : Fee) (W : List Nat)
    (ok : Eight.pass B s f W = true) : Step B s := by
  obtain ⟨⟨hs,hw⟩,hm⟩ : (Eight.shape s f = true ∧
      (decide (s.tag < 10) || W.isEmpty) = true) ∧ fills s B W (demand s f) = true := by
    simpa only [Eight.pass,Bool.and_eq_true] using ok
  refine ⟨f,hs,?_⟩
  intro x hx
  obtain ⟨t,ht,p,hp⟩ := fills_hit hm (demand_hit hs hx)
  refine ⟨?_,t,ht,p,hp⟩
  rcases Bool.or_eq_true_iff.mp hw with small|empty
  · exact of_decide_eq_true small
  · obtain ⟨a,_⟩ := Bool.and_eq_true_iff.mp hm
    have eq := congrArg (fun y : Nat => y.testBit (index x)) (eq_of_beq a)
    have hit := demand_hit hs hx
    change (demand s f &&& linkMarks W).testBit (index x) = (demand s f).testBit (index x) at eq
    rw [Nat.testBit_and,hit] at eq
    cases W <;> simp [linkMarks] at empty eq

def Linked : List Pos → List Pos → Prop
  | _, [] => True
  | B, s :: T => Step B s ∧ Linked (s :: B) T

end Eight
