module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# Local constraints for three translates

Adapted from the integer TripleLocal and TripleCycle arguments in proof7.
All cancellations here are translations. The two endpoints of a forbidden
progression may coincide.
-/

namespace AbelianTriple
open Finset

variable {G : Type*} [AddCommGroup G]

/-- Forbids a nonconstant progression even when the endpoints coincide. -/
def Free (S : Finset G) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = y + y → x = y ∧ y = z

lemma Free.subset {S A : Finset G} (h : Free S) (hs : A ⊆ S) : Free A :=
  fun x hx y hy z hz => h x (hs hx) y (hs hy) z (hs hz)

namespace Rows

variable {S T : Finset G} {x a b c : G}

/-- The entry in row x, column i, occurs in a different row. -/
def Shared (S T : Finset G) (x i : G) : Prop :=
  ∃ j ∈ T, j ≠ i ∧ x + (i-j) ∈ S

/-- After excluding any one column, a shared label remains. -/
def Dense (S T : Finset G) : Prop :=
  ∀ x ∈ S, ∀ i : G, ∃ j ∈ T, j ≠ i ∧ Shared S T x j

structure Frame (T : Finset G) (a b c : G) : Prop where
  ha : a ∈ T
  hb : b ∈ T
  hc : c ∈ T
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  cases : ∀ i ∈ T, i = a ∨ i = b ∨ i = c

omit [AddCommGroup G] in
lemma frame (n : T.card = 3) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : Frame T a b c := by
  classical
  refine ⟨ha,hb,hc,ab,ac,bc,?_⟩
  have len : ({a,b,c} : Finset G).card = 3 := card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩
  have sub : ({a,b,c} : Finset G) ⊆ T := by simp [insert_subset_iff,ha,hb,hc]
  have eq := eq_of_subset_of_card_le sub (by omega)
  rw [← eq]
  simp

omit [AddCommGroup G] in
lemma Frame.rot (t : Frame T a b c) : Frame T b c a :=
  ⟨t.hb,t.hc,t.ha,t.bc,t.ab.symm,t.ac.symm,fun i hi => by have := t.cases i hi; tauto⟩

omit [AddCommGroup G] in
lemma Frame.swap (t : Frame T a b c) : Frame T a c b :=
  ⟨t.ha,t.hc,t.hb,t.ac,t.ab,t.bc.symm,fun i hi => by have := t.cases i hi; tauto⟩

lemma arrows (t : Frame T a b c) (h : Shared S T x a) :
    x + (a-b) ∈ S ∨ x + (a-c) ∈ S := by
  obtain ⟨j,hj,ne,hj'⟩ := h
  rcases t.cases j hj with rfl|rfl|rfl
  · contradiction
  · exact .inl hj'
  · exact .inr hj'

lemma other (d : Dense S T) (t : Frame T a b c) (hx : x ∈ S) :
    x + (b-c) ∈ S ∨ x + (b-a) ∈ S ∨ x + (c-a) ∈ S ∨ x + (c-b) ∈ S := by
  obtain ⟨j,hj,ne,hj'⟩ := d x hx a
  rcases t.cases j hj with rfl|rfl|rfl
  · contradiction
  · have := arrows t.rot hj'
    tauto
  · exact .inr (.inr (arrows t.rot.rot hj'))

lemma forbidden (ap : Free S) {u v w : G}
    (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v) (hw : w ∈ S) (e : u+w = v+v) : False :=
  ne (ap _ hu _ hv _ hw e).1

lemma step_ne (x : G) (h : a ≠ b) : x + (a-b) ≠ x := by
  simpa only [ne_eq, add_eq_left, sub_eq_zero] using h

lemma offset {y : G} (h : x+a = y+b) : x+(a-b) = y :=
  (add_sub_assoc x a b).symm.trans (sub_eq_iff_eq_add.mpr h)

lemma outside (ap : Free S) (d : Dense S T) (t : Frame T a b c)
    (hx : x ∈ S) (hy : x+(a-b) ∈ S) (hz : x+(a-c) ∈ S) :
    x+(b-c) ∈ S ∨ x+(c-b) ∈ S := by
  rcases other d t hx with h|h|h|h
  · exact .inl h
  · exact (forbidden ap hy hx (step_ne x t.ab) h (by abel)).elim
  · exact (forbidden ap hz hx (step_ne x t.ac) h (by abel)).elim
  · exact .inr h

/-- A triply represented sum would force two incompatible neighbours. -/
theorem no_three (ap : Free S) (d : Dense S T) (t : Frame T a b c)
    {y z : G} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (xy : x+a=y+b) (xz : x+a=z+c) : False := by
  have A := outside ap d t hx (by rwa [offset xy]) (by rwa [offset xz])
  have B := outside ap d t.rot hy (by rwa [offset (xy.symm.trans xz)]) (by rwa [offset xy.symm])
  have C := outside ap d t.rot.rot hz (by rwa [offset xz.symm]) (by rwa [offset (xz.symm.trans xy)])
  rw [← offset xy] at B
  rw [← offset xz] at C
  rcases A with al|ar
  · rcases B with bl|br
    · exact forbidden ap al hx (step_ne x t.bc) bl (by abel)
    · rw [← offset xz] at hz
      refine forbidden ap al hz ?_ br (by abel)
      intro h
      exact t.ab (by simpa using congrArg (fun s => s + c) (add_left_cancel h).symm)
  · rcases C with cl|cr
    · rw [← offset xy] at hy
      refine forbidden ap ar hy ?_ cl (by abel)
      intro h
      exact t.ac (by simpa using congrArg (fun s => s + b) (add_left_cancel h).symm)
    · exact forbidden ap ar hx (step_ne x t.bc.symm) cr (by abel)

end Rows
end AbelianTriple
