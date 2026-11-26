import Mathlib.Tactic

namespace CoverForty.RowKnapsack

structure Choice where
  cost : Nat
  gain : Int
  deriving DecidableEq, Repr

/-- One choice from each group, with the indicated total cost and gain. -/
inductive Achievable : List (List Choice) → Nat → Int → Prop
  | nil : Achievable [] 0 0
  | cons {group : List Choice} {groups : List (List Choice)} {x : Choice} {c : Nat} {g : Int}
      (mem : x ∈ group) (rest : Achievable groups c g) :
      Achievable (group :: groups) (x.cost + c) (x.gain + g)

private def optionMax (a b : Option Int) : Option Int :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (max x y)

private def Below (g : Int) (value : Option Int) : Prop :=
  ∃ m, value = some m ∧ g ≤ m

private theorem belowMaxLeft {g : Int} {a b : Option Int} (h : Below g a) :
    Below g (optionMax a b) := by
  obtain ⟨m,rfl,le⟩ := h
  cases b with
  | none => exact ⟨m,rfl,le⟩
  | some n => exact ⟨_,rfl,le.trans (le_max_left _ _)⟩

private theorem belowMaxRight {g : Int} {a b : Option Int} (h : Below g b) :
    Below g (optionMax a b) := by
  obtain ⟨m,rfl,le⟩ := h
  cases a with
  | none => exact ⟨m,rfl,le⟩
  | some n => exact ⟨_,rfl,le.trans (le_max_right _ _)⟩

private theorem belowFold {g : Int} {f : Choice → Option Int} {xs : List Choice}
    {seed : Option Int} (h : Below g seed ∨ ∃ x ∈ xs, Below g (f x)) :
    Below g (xs.foldl (fun acc x => optionMax acc (f x)) seed) := by
  induction xs generalizing seed with
  | nil => simpa using h
  | cons x xs ih =>
    apply ih
    rcases h with seedBound | ⟨y,mem,yBound⟩
    · exact Or.inl (belowMaxLeft seedBound)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact Or.inl (belowMaxRight yBound)
      · exact Or.inr ⟨y,mem,yBound⟩

private def candidate {B : Nat} (tail : Vector (Option Int) (B + 1)) (b : Fin (B + 1))
    (x : Choice) : Option Int :=
  if h : x.cost ≤ b.val then
    (tail.get ⟨b.val - x.cost, by omega⟩).map (x.gain + ·)
  else none

/-- Each layer computes the gain bounds once for capacities from zero through B. -/
private def table (B : Nat) : List (List Choice) → Vector (Option Int) (B + 1)
  | [] => Vector.ofFn fun _ => some 0
  | xs :: rest =>
    let tail := table B rest
    Vector.ofFn fun b => xs.foldl (fun acc x => optionMax acc (candidate tail b x)) none

/-- The computed bound at the requested capacity. -/
def bound (B : Nat) (groups : List (List Choice)) : Option Int :=
  (table B groups).get ⟨B,Nat.lt_succ_self B⟩

private theorem getOfFn {n : Nat} (f : Fin n → Option Int) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val]'(i.isLt) = _
  rw [Vector.getElem_ofFn]

private theorem table_sound {groups : List (List Choice)} {c : Nat} {g : Int}
    (sel : Achievable groups c g) {B : Nat} {b : Fin (B + 1)} (fits : c ≤ b.val) :
    Below g ((table B groups).get b) := by
  induction sel generalizing b with
  | nil => simp [table,Below,getOfFn]
  | @cons xs rest x c g mem sel ih =>
    simp only [table,getOfFn]
    apply belowFold
    right
    refine ⟨x,mem,?_⟩
    have xfits : x.cost ≤ b.val := by omega
    have cf : c ≤ b.val - x.cost := by omega
    obtain ⟨m,hm,gm⟩ := ih (b := ⟨b.val - x.cost,by omega⟩) cf
    exact ⟨x.gain + m,by simp [candidate,xfits,hm],by omega⟩

theorem bound_sound {groups : List (List Choice)} {c B : Nat} {g : Int}
    (sel : Achievable groups c g) (fits : c ≤ B) :
    ∃ m, bound B groups = some m ∧ g ≤ m :=
  table_sound sel fits

/-- A capacity with no feasible selection satisfies every claimed upper bound. -/
def check (B : Nat) (groups : List (List Choice)) (limit : Int) : Bool :=
  match bound B groups with
  | none => true
  | some m => decide (m ≤ limit)

theorem check_sound {groups : List (List Choice)} {c B : Nat} {g limit : Int}
    (cert : check B groups limit = true) (sel : Achievable groups c g) (fits : c ≤ B) :
    g ≤ limit := by
  obtain ⟨m,hm,gm⟩ := bound_sound sel fits
  simp [check,hm] at cert
  exact gm.trans cert

private def repeated : List (List Choice) :=
  List.replicate 4 [⟨0,-2⟩,⟨5,2⟩,⟨8,4⟩]

example : check 16 repeated 4 = true := by decide +kernel
example : check 16 repeated 3 = false := by decide +kernel
example : bound 3 [[⟨0,-6⟩,⟨4,3⟩]] = some (-6) := by decide +kernel
example : bound 1 [[⟨2,3⟩]] = none := by decide +kernel

#print axioms check_sound

end CoverForty.RowKnapsack
