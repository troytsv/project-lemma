module

public import Lemma040.LJForms
public import Lemma040.RPLink

@[expose] public section

namespace Heavy16.Certificate
open Finset Heavy
set_option autoImplicit false

/-- Rows in the supplied index have actual proofs on their own tapes. -/
def Suffixes (rows : List Nat → Prop) : Prop :=
  ∀ fs, rows fs → ∃ pages, Certified fs pages

def Reaches (rows : List Nat → Prop) (F : Family) : Prop :=
  ∃ fs e, rows fs ∧ Global.fixes e ∧ Global.send e F = Global.fam fs

theorem cover_of_row {rows : List Nat → Prop} {F : Family}
    (enter : Reaches rows F) (suffix : Suffixes rows) : Covered F := by
  obtain ⟨fs,e,member,fix,image⟩ := enter
  obtain ⟨pages,ok⟩ := suffix fs member
  exact ⟨fs,pages,e,fix,image,ok⟩

variable {A : Family} {w : Weight}

/-- One of the tied choices on the current reweighting suffices. -/
theorem at_scale {v : Weight} (h : Scaled A w v) (many : 7 ≤ (Global.fours A).card)
    (high : Price.Closed A v)
    (access : t A v ≤ 10 → ∃ F x, Top A v F x ∧ Covered F) : Classified A := by
  have few := Price.ten h high
  obtain ⟨F,x,k,c⟩ := access few
  exact classify h k few many c

/-- Two explicit obligations on the given family. No optimality is assumed.
The low obligation may use its own tie choice for each scaled weight. -/
theorem original
    (sub : ∀ S ∈ A, S ⊆ range 16)
    (meet : ∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty)
    (wn : ∀ S ∈ A, 0 ≤ w S)
    (cap : ∀ i ∈ range 16, (∑ S ∈ A, if i ∈ S then w S else 0) ≤ 1)
    (mass : 41 ≤ 12 * (∑ S ∈ A, w S))
    (many : 7 ≤ (Global.fours A).card)
    (high : ∀ v, Scaled A w v → Price.Closed A v)
    (access : ∀ v, Scaled A w v → t A v ≤ 10 → ∃ F x, Top A v F x ∧ Covered F) :
    Forms A := by
  obtain ⟨v,h,_⟩ := Price.choose A w sub meet wn cap mass
  exact forms (at_scale h many (high v h) (access v h))

/-- Index version. One supplied predicate on ordered rows joins the
six-row entrance to the checked suffixes. Only the low range is needed. -/
theorem via_index (rows : List Nat → Prop)
    (sub : ∀ S ∈ A, S ⊆ range 16)
    (meet : ∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty)
    (wn : ∀ S ∈ A, 0 ≤ w S)
    (cap : ∀ i ∈ range 16, (∑ S ∈ A, if i ∈ S then w S else 0) ≤ 1)
    (mass : 41 ≤ 12 * (∑ S ∈ A, w S))
    (many : 7 ≤ (Global.fours A).card)
    (high : ∀ v, Scaled A w v → Price.Closed A v)
    (enter : ∀ F v x n, Six F v x n → n ≤ 10 → Reaches rows F)
    (suffix : Suffixes rows) :
    Forms A := by
  obtain ⟨v,h,_,limit,⟨F,x,k⟩,best⟩ := Price.choose A w sub meet wn cap mass
  have few := limit (high v h)
  have reached := enter F v x (t A v) (best F x k).1.test few
  exact forms (classify h k few many (cover_of_row reached suffix))

end Heavy16.Certificate
