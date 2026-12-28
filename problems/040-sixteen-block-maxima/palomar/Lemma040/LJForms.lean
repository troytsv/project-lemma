module

public import Lemma040.LJCore

@[expose] public section

namespace Heavy16.Certificate
open Finset Heavy
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 1400000

/-- With coordinates x,y mod 3, the four labels are
x, 3+y, 6+(x+y mod 3), 9+(x-y mod 3). Omit (0,0) and (0,1). -/
def pencils7 : Family :=
  {{0,5,8,10}, {1,3,7,10}, {1,4,8,9}, {1,5,6,11},
   {2,3,8,11}, {2,4,6,10}, {2,5,7,9}}

def pencils8 : Family := insert {0,4,7,11} pencils7

def grid7 : Family :=
  {{0,1,2,3}, {0,4,5,6}, {1,4,7,8}, {2,5,7,9},
   {3,6,7,10}, {0,8,9,10}, {0,7,11,12}}

def fourth7 : Family :=
  {{0,1,2,3}, {0,4,5,6}, {0,7,8,9}, {1,4,7,10},
   {1,5,8,11}, {2,4,8,12}, {2,5,9,10}}

theorem models :
    Global.fam (Kind.model .eight) = pencils8 ∧ Global.fam (Kind.model .seven) = pencils7 ∧
    Global.fam (Kind.model .grid) = grid7 ∧ Global.fam (Kind.model .special) = fourth7 ∧
    pencils8.card = 8 ∧ pencils7.card = 7 ∧ grid7.card = 7 ∧ fourth7.card = 7 := by
  decide +kernel

/-- Only the eight-pencil alternative permits additional fours. -/
def Forms (A : Family) : Prop :=
  ∃ f : Equiv.Perm Nat, Global.fixes f ∧
    (pencils8 ⊆ Global.send f (Global.fours A) ∨
     Global.send f (Global.fours A) = pencils7 ∨
     Global.send f (Global.fours A) = grid7 ∨
     Global.send f (Global.fours A) = fourth7)

theorem forms {A : Family} (ok : Classified A) : Forms A := by
  obtain ⟨kind,f,fix,n₁,n₂,sub,exactly⟩ := ok
  obtain ⟨eight,seven,grid,special,_⟩ := models
  refine ⟨f,fix,?_⟩
  cases kind with
  | six1 => exact (n₁ rfl).elim
  | six2 => exact (n₂ rfl).elim
  | eight => exact .inl (eight ▸ sub)
  | seven => exact .inr (.inl ((exactly (by intro e; cases e)).2.trans seven))
  | grid => exact .inr (.inr (.inl ((exactly (by intro e; cases e)).2.trans grid)))
  | special => exact .inr (.inr (.inr ((exactly (by intro e; cases e)).2.trans special)))

end Heavy16.Certificate
