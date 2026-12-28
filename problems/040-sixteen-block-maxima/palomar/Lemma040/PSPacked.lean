module

public import Lemma040.PSMasks

@[expose] public section

namespace Capacity16.Pencil7.Pay
open Column Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- At guard position 20*x+19, all labels of m below n are present in x. -/
def allIn (m : Nat) : Nat → Nat
  | 0 => half * ones 16
  | n+1 => if m.testBit n then col n &&& allIn m n else allIn m n

private theorem allIn_spec (m x : Nat) (hx : x < 2^16) (n : Nat) (hn : n ≤ 16) :
    (allIn m n).testBit (index x) = true ↔
      ∀ i < n, m.testBit i = true → x.testBit i = true := by
  induction n with
  | zero => simp [allIn, all_guard x hx]
  | succ n ih =>
    have low : n < 16 := hn
    rw [allIn]
    by_cases b : m.testBit n
    · rw [ite_eq_left b, Nat.testBit_and, Bool.and_eq_true, col_bit _ _ hx low, ih low.le]
      constructor
      · intro h i hi eq
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
        · exact h.1
        · exact h.2 i lt eq
      · intro h
        exact ⟨h n (Nat.lt_succ_self n) b,fun i hi => h i (by omega)⟩
    · rw [ite_eq_right b, ih low.le]
      constructor
      · intro h i hi eq
        have off : i ≠ n := by intro e; exact b (e ▸ eq)
        exact h i (by omega) eq
      · exact fun h i hi => h i (by omega)

/-- Union of the cones above the retained fours, distinct from exact omissions. -/
def cones : List Nat → Nat
  | [] => 0
  | m :: ms => allIn m 16 ||| cones ms

theorem cones_spec (ms : List Nat) {x : Nat} (hx : x < 2^16) :
    (cones ms).testBit (index x) = true ↔ ∃ m ∈ ms, cells m ⊆ cells x := by
  induction ms with
  | nil => simp [cones]
  | cons m ms ih =>
    rw [cones, Nat.testBit_or, Bool.or_eq_true, allIn_spec m x hx _ le_rfl, ih]
    have eq : (∀ i < 16, m.testBit i = true → x.testBit i = true) ↔ cells m ⊆ cells x :=
      ⟨fun h _ hi => mem_cells.mpr ⟨(mem_cells.mp hi).1,h _ (mem_cells.mp hi).1 (mem_cells.mp hi).2⟩,
       fun h i lo b => (mem_cells.mp (h (mem_cells.mpr ⟨lo,b⟩))).2⟩
    rw [eq]
    simp

structure Price where
  d : Nat
  g : List Nat
  h : List Nat

def Price.G (p : Price) (i : Nat) := p.g[i]?.getD 0
def Price.H (p : Price) (j : Nat) := p.h[j]?.getD 0
def Price.S (p : Price) := (range 16).sum p.G
def Price.T (p : Price) := (range 7).sum p.H
def Price.bill (p : Price) (X : Mask) :=
  X.sum p.G + (range 7).sum (fun j => if pencil j ⊆ X then p.H j else 0)

/-- The hit list and the exact omissions are local to one price, and are
    justified separately. For larger masks only guard bits are inspected. -/
def packed (p : Price) (hit ban : List Nat) : Bool :=
  let w := wanted (masks ++ hit)
  w &&& (flags p.g p.d ||| (cones masks ||| Ninth.marks ban)) == w

def accept (p : Price) (hit ban : List Nat) : Bool :=
  (p.g.length == 16 && p.h.length == 7 && decide (p.g.sum < half) && decide (p.d ≤ half)) &&
  (List.range 7).all (fun j => decide (p.d ≤ cost p.g (tag j) + p.H j)) &&
  packed p hit ban

/-- A hit need not itself be a member, e.g. a wall in a two-way split.
    A ban removes exactly one set. -/
structure Applies (B : Family) (hit ban : List Nat) : Prop where
  meets : ∀ X ∈ B, ∀ m ∈ hit, (X ∩ cells m).Nonempty
  absent : ∀ m ∈ ban, cells m ∉ B

theorem packed_sound (p : Price) (hit ban : List Nat)
    (len : p.g.length = 16) (sm : p.g.sum < half) (lim : p.d ≤ half)
    (ok : packed p hit ban = true)
    {X : Mask} (dom : X ⊆ range 16) (sz : 5 ≤ X.card)
    (meet : ∀ m ∈ masks ++ hit, (X ∩ cells m).Nonempty)
    (notCone : ∀ j ∈ range 7, ¬ pencil j ⊆ X)
    (off : ∀ m ∈ ban, cells m ≠ X) : p.d ≤ X.sum p.G := by
  obtain ⟨x,hx,rfl⟩ := represent X dom
  have targetBit := (target (masks ++ hit) x hx).mpr
    ⟨by rwa [count_card],fun m hm => (intersects_iff _ _).mpr (meet m hm)⟩
  have eq : wanted (masks ++ hit) &&& (flags p.g p.d ||| (cones masks ||| Ninth.marks ban)) =
      wanted (masks ++ hit) := eq_of_beq ok
  have bit := congrArg (fun z => z.testBit (index x)) eq
  simp only [Nat.testBit_and,targetBit,Bool.true_and,Nat.testBit_or,Bool.or_eq_true,
    flag _ _ _ len hx sm lim,cones_spec _ hx,Ninth.marks_bit] at bit
  rcases bit with yes|⟨m,hm,incl⟩|skip
  · rw [cost_sum _ len] at yes
    exact yes
  · obtain ⟨j,hj,rfl⟩ := from_list hm
    exact (notCone j hj incl).elim
  · exact (off x skip rfl).elim

end Capacity16.Pencil7.Pay
