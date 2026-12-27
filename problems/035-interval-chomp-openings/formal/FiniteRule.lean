/- Check a finite labelled graph. The data supplier is untrusted. No sorting
   hypothesis, no unique key hypothesis, no closed-domain hypothesis. -/
namespace CheckGame

inductive Tree
| leaf (key result : Nat)
| fork (boundary : Nat) (l r : Tree)

def label : Tree → Nat → Nat
| .leaf k v, x => if k=x then v else 0
| .fork k l r, x => if x<k then label l x else label r x

def every (p : Nat → Bool) : Tree → Bool
| .leaf k _ => p k
| .fork _ l r => every p l && every p r

variable {t : Tree} {x : Nat} {p : Nat → Bool}

theorem visit (ok : every p t) (h : label t x ≠ 0) : p x := by
  induction t with
  | leaf k v =>
    simp only [label] at h
    by_cases e : k=x
    · exact e ▸ ok
    simp [e] at h
  | fork k l r il ir =>
    rw [every,Bool.and_eq_true] at ok
    simp only [label] at h
    split at h
    · exact il ok.1 h
    · exact ir ok.2 h

structure Game where
  mark : Nat → Bool
  children : Nat → List Nat

def check (g : Game) (t : Tree) (x : Nat) : Bool :=
  let children := g.children x
  let expected := if g.mark x || children.any (fun y => label t y == 1) then 2 else 1
  (label t x == expected) && children.all fun y => decide (y<x) && label t y != 0

def verified (g : Game) (t : Tree) := every (check g t) t
def Known (t : Tree) (x : Nat) := label t x ≠ 0

theorem rule {g : Game} (ok : verified g t) (seen : Known t x) :
    (∀ y ∈ g.children x, y<x ∧ Known t y) ∧
    (label t x = 1 ↔ ¬g.mark x ∧ ∀ y ∈ g.children x, label t y ≠ 1) := by
  have v := visit (p:=check g t) ok seen
  simp [check,List.all_eq_true,List.any_eq_true, Known] at v ⊢
  constructor
  · exact v.2
  rw [v.1]
  split <;> simp_all
  intro no
  exact ‹_ ∨ _›.resolve_left (by simp [no])

theorem correct {g : Game} {P : Nat → Prop} (ok : verified g t)
    (law : ∀ z, Known t z → (P z ↔ ¬g.mark z ∧ ∀ y ∈ g.children z, ¬P y))
    (seen : Known t x) : P x ↔ label t x = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have v := rule ok seen
    rw [law x seen, v.2]
    apply and_congr_right
    intro _
    exact forall_congr' fun y => forall_congr' fun b =>
      not_congr (ih y (v.1 y b).1 (v.1 y b).2)

end CheckGame

