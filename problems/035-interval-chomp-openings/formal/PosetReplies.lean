import Init
import ReadBlind

/-! Fixed responses in a game that deletes the chosen point and all points above it. -/

set_option autoImplicit false
set_option warningAsError true

namespace PosetReplies

variable {α : Type}

structure Order (L : α → α → Prop) : Prop where
  refl : ∀ x, L x x
  trans : ∀ {x y z}, L x y → L y z → L x z
  antisymm : ∀ {x y}, L x y → L y x → x = y

def strict (L : α → α → Prop) (B : α → Prop) (x y : α) : Prop :=
  B x ∧ B y ∧ L x y ∧ x ≠ y

def cut (L : α → α → Prop) (B : α → Prop) (x y : α) : Prop :=
  B y ∧ ¬ L x y

/-- A legal single move takes B to D. Accessibility of B rules out infinite plays. -/
def Step (L : α → α → Prop) (D B : α → Prop) : Prop :=
  ∃ x, B x ∧ D = cut L B x

def pair (L : α → α → Prop) (f : α → α) (B : α → Prop) (x : α) : α → Prop :=
  cut L (cut L B x) (f x)

def Legal (L : α → α → Prop) (f : α → α) (B : α → Prop) : Prop :=
  ∀ x, B x → cut L B x (f x)

def TwoRounds (L : α → α → Prop) (f : α → α) (B : α → Prop) : Prop :=
  Legal L f B ∧ ∀ x, B x → Legal L f (pair L f B x)

/-- A well-founded strategy tree. Every available attack has a legal reply,
and the same function answers on the remaining board. The empty board is a leaf. -/
inductive Wins (L : α → α → Prop) (f : α → α) : (α → Prop) → Prop where
  | play {B} (legal : Legal L f B) (next : ∀ x, B x → Wins L f (pair L f B x)) :
    Wins L f B

variable {L : α → α → Prop} {B : α → Prop} {f : α → α}

theorem Wins.legal (win : Wins L f B) : Legal L f B := by
  cases win with
  | play legal _ => exact legal

theorem Wins.after (win : Wins L f B) (x : α) (hx : B x) : Wins L f (pair L f B x) := by
  cases win with
  | play _ next => exact next x hx

theorem two_rounds (term : Acc (Step L) B) : Wins L f B ↔ TwoRounds L f B := by
  constructor
  · intro win
    exact ⟨win.legal, fun x hx => (win.after x hx).legal⟩
  intro test
  -- At every later board the first-turn condition holds and the board lies in B.
  suffices ∀ C, Acc (Relation.TransGen (Step L)) C →
      (∀ y, C y → B y) → Legal L f C → Wins L f C from
    this B term.transGen (fun _ h => h) test.1
  intro C ac
  induction ac with
  | intro C _ ih =>
    intro sub legal
    refine Wins.play legal fun x hx => ih (pair L f C x) ?_ ?_ ?_
    · exact .tail (.single ⟨f x, legal x hx, rfl⟩) ⟨x, hx, rfl⟩
    · exact fun y hy => sub y hy.1.1
    · intro y hy
      have here := legal y hy.1.1
      have there := test.2 x (sub x hx) y ⟨⟨sub y hy.1.1, hy.1.2⟩, hy.2⟩
      exact ⟨⟨⟨here.1, there.1.1.2⟩, there.1.2⟩, here.2⟩

/-- A responding strategy cannot also win after one legal opening. -/
theorem Wins.no_option (win : Wins L f B) : ∀ x, B x → ¬ Wins L f (cut L B x) := by
  induction win with
  | play legal _ ih =>
    intro x hx other
    exact ih x hx (f (f x)) (other.legal (f x) (legal x hx)) (other.after (f x) (legal x hx))

theorem Wins.incomparable (win : Wins L f B) (ord : Order L) (x : α) (hx : B x) :
    ¬ L (f x) x := by
  intro below
  have same : pair L f B x = cut L B (f x) := by
    funext y
    apply propext
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun xy => h.2 (ord.trans below xy)⟩, h.2⟩⟩
  apply win.no_option (f x) (win.legal x hx).1
  rw [← same]
  exact win.after x hx

theorem Wins.injective (win : Wins L f B) (ord : Order L) {x y : α}
    (hx : B x) (hy : B y) (same : f x = f y) : x = y := by
  have precedes : ∀ a b, B a → B b → f a = f b → L a b := by
    intro a b ha hb eq
    apply Classical.byContradiction
    intro ab
    have alive : pair L f B a b := ⟨⟨hb, ab⟩, eq.symm ▸ win.incomparable ord b hb⟩
    have reply := (win.after a ha).legal b alive
    exact reply.1.2 (eq ▸ ord.refl (f a))
  exact ord.antisymm (precedes x y hx hy same) (precedes y x hy hx same.symm)

theorem Wins.involution (win : Wins L f B) (ord : Order L) (wf : WellFounded (strict L B)) :
    ∀ x, B x → f (f x) = x := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro hx
    have hx' := (win.legal x hx).1
    have hx'' := (win.legal (f x) hx').1
    have le : L (f (f x)) x := by
      apply Classical.byContradiction
      intro above
      have alive : pair L f B (f x) x := ⟨⟨hx, win.incomparable ord x hx⟩, above⟩
      exact ((win.after (f x) hx').legal x alive).1.1.2 (ord.refl (f x))
    apply Classical.byContradiction
    intro ne
    have lower := ih (f (f x)) ⟨hx'', hx, le, ne⟩ hx''
    exact ne (win.injective ord hx'' hx
      (win.injective ord (win.legal _ hx'').1 hx' lower))

def Minimal (L : α → α → Prop) (C : α → Prop) (x : α) : Prop :=
  C x ∧ ∀ y, C y → L y x → y = x

def peel (L : α → α → Prop) (B : α → Prop) : Nat → α → Prop
  | 0 => B
  | n+1 => fun x => peel L B n x ∧ ¬ Minimal L (peel L B n) x

def layer (L : α → α → Prop) (B : α → Prop) (n : Nat) : α → Prop :=
  Minimal L (peel L B n)

/-- Minimal points have minimal mates in every subset made up of whole pairs. -/
theorem Wins.mates (win : Wins L f B) (ord : Order L) (wf : WellFounded (strict L B))
    {C : α → Prop} (sub : ∀ x, C x → B x) (closed : ∀ x, C x → C (f x)) :
    ∀ x, Minimal L C x → Minimal L C (f x) := by
  have inv := win.involution ord wf
  intro x hx
  refine ⟨closed x hx.1, ?_⟩
  intro y hy le
  by_cases yx : L y x
  · have eq := hx.2 y hy yx
    exact False.elim ((win.legal x (sub x hx.1)).2 (eq ▸ le))
  by_cases fyx : L (f y) x
  · have eq := hx.2 (f y) (closed y hy) fyx
    exact (inv y (sub y hy)).symm.trans (congrArg f eq)
  have alive : pair L f B y x := ⟨⟨sub x hx.1, yx⟩, fyx⟩
  exact False.elim (((win.after y (sub y hy)).legal x alive).1.1.2 le)

/-- Remaining boards under removal of all minima and arbitrary intersections
inside B. This includes limit stages of successive removal. -/
inductive Remaining (L : α → α → Prop) (B : α → Prop) : (α → Prop) → Prop where
  | start : Remaining L B B
  | strip {C} (prev : Remaining L B C) :
    Remaining L B (fun x => C x ∧ ¬ Minimal L C x)
  | inf {I : Type} (D : I → α → Prop) (prev : ∀ i, Remaining L B (D i)) :
    Remaining L B (fun x => B x ∧ ∀ i, D i x)

theorem minimal_layers (ord : Order L) (wf : WellFounded (strict L B)) (win : Wins L f B) :
    ∀ {C}, Remaining L B C →
      (∀ x, C x → C (f x)) ∧ (∀ x, Minimal L C x → Minimal L C (f x)) := by
  have stable : ∀ {C}, Remaining L B C → (∀ x, C x → B x) ∧ (∀ x, C x → C (f x)) := by
    intro C hC
    induction hC with
    | start => exact ⟨fun _ h => h, fun x h => (win.legal x h).1⟩
    | strip _ ih =>
      refine ⟨fun x h => ih.1 x h.1, ?_⟩
      intro x h
      refine ⟨ih.2 x h.1, ?_⟩
      intro isMin
      have back := win.mates ord wf ih.1 ih.2 (f x) isMin
      rw [win.involution ord wf x (ih.1 x h.1)] at back
      exact h.2 back
    | inf _ _ ih =>
      exact ⟨fun _ h => h.1, fun x h => ⟨(win.legal x h.1).1, fun i => (ih i).2 x (h.2 i)⟩⟩
  intro C hC
  have h := stable hC
  exact ⟨h.2, win.mates ord wf h.1 h.2⟩

theorem fixed_pairs (ord : Order L) (wf : WellFounded (strict L B)) (win : Wins L f B) :
    (∀ x, B x → B (f x) ∧ f (f x) = x ∧ ¬ L x (f x) ∧ ¬ L (f x) x) ∧
    (∀ n x, layer L B n x → layer L B n (f x)) := by
  have inv := win.involution ord wf
  constructor
  · exact fun x hx => ⟨(win.legal x hx).1, inv x hx, (win.legal x hx).2,
      win.incomparable ord x hx⟩
  intro n
  have h : Remaining L B (peel L B n) := by
    induction n with
    | zero => exact .start
    | succ _ ih => exact .strip ih
  exact (minimal_layers ord wf win h).2

end PosetReplies

/-! The order and response trees on the interval semigroup.
The same cut works after deleting points from the initial board. -/
namespace IntervalReplies

open PosetReplies

variable {a c : Nat} {B : Nat → Prop} {f : Nat → Nat}

theorem order (a c : Nat) : Order (Fixed.Hit a c) :=
  ⟨Fixed.self a c, fun h k => h.trans k, fun h k => Nat.le_antisymm h.far k.far⟩

theorem wellFounded (a c : Nat) (B : Nat → Prop) :
    WellFounded (strict (Fixed.Hit a c) B) := by
  refine ⟨fun x => ?_⟩
  induction x using Nat.strongRecOn with
  | ind x ih =>
    refine .intro x ?_
    rintro y ⟨_, _, hit, ne⟩
    exact ih y (Nat.lt_of_le_of_ne hit.far ne)

theorem strategy (lt : c < a) :
    CheckBlind.Always a c f B ↔ Wins (Fixed.Hit a c) f B := by
  rw [CheckBlind.bridge lt]
  constructor
  · intro h
    induction h with
    | turns law _ ih => exact .play law ih
  intro h
  induction h with
  | play law _ ih => exact .turns law ih

private theorem finiteBoard (n : Nat) (bound : ∀ y, B y → y < n) :
    Acc (Step (Fixed.Hit a c)) B := by
  induction e : Interval.count B n using Nat.strongRecOn generalizing B with
  | ind k ih =>
    refine .intro B ?_
    rintro _ ⟨x, hx, rfl⟩
    have sub : ∀ y, cut (Fixed.Hit a c) B x y → B y := fun _ h => h.1
    have erase : ¬cut (Fixed.Hit a c) B x x := fun h => h.2 (Fixed.self a c x)
    have dec := Interval.size_down sub hx erase n (bound x hx)
    rw [e] at dec
    exact ih _ dec (fun y hy => bound y (sub y hy)) rfl

theorem terminates (lt : c < a) (P : Nat → Prop) : Acc (Step (Fixed.Hit a c)) P := by
  refine .intro P ?_
  rintro _ ⟨x, _, rfl⟩
  apply finiteBoard (x + a*a)
  rintro y ⟨_, alive⟩
  exact Nat.lt_of_not_ge (fun h => alive ⟨y-x, Fixed.above lt (by omega), by omega⟩)

theorem two_moves (lt : c < a) :
    CheckBlind.Always a c f B ↔
      (∀ x, B x → Physical.take a c B x (f x)) ∧
      ∀ x, B x → ∀ y, Physical.take a c (Physical.take a c B x) (f x) y →
        Physical.take a c (Physical.take a c (Physical.take a c B x) (f x)) y (f y) := by
  rw [strategy lt, two_rounds (terminates lt B)]
  simp only [Fixed.same lt]
  rfl

theorem pairs (lt : c < a) (h : CheckBlind.Always a c f B) :
    (∀ x, B x → B (f x) ∧ f (f x) = x ∧ ¬Fixed.Hit a c x (f x) ∧ ¬Fixed.Hit a c (f x) x) ∧
    (∀ {C : Nat → Prop}, Remaining (Fixed.Hit a c) B C →
      ∀ x, Minimal (Fixed.Hit a c) C x → Minimal (Fixed.Hit a c) C (f x)) := by
  have w := (strategy lt).mp h
  have o := order a c
  have wf := wellFounded a c B
  exact ⟨(fixed_pairs o wf w).1, fun {_} q => (minimal_layers o wf w q).2⟩

end IntervalReplies
