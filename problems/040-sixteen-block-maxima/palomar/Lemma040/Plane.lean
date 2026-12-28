module

public import Lemma040.Miss

@[expose] public section

namespace Cov

/-- Masks code subsets of the labels 0,...,15. Bit 0 is the first label. -/
def count (n x : Nat) := ((List.range n).filter (fun i => x.testBit i)).length

def Four (x : Nat) : Prop := x < 2^16 ∧ count 16 x = 4

def Meets (x a : Nat) : Prop :=
  ∃ i, i < 16 ∧ x.testBit i = true ∧ a.testBit i = true

def Good (A : List Nat) (x : Nat) : Prop :=
  Four x ∧ x ∉ A ∧ ∀ a ∈ A, Meets x a

/-- A bit for each mask. The upper half includes the last label and needs one fewer. -/
def layer (n k : Nat) : Nat :=
  match n with
  | 0 => if k = 0 then 1 else 0
  | n+1 => layer n k ||| (if k = 0 then 0 else layer n (k-1) <<< (2^n))

theorem count_succ (x n : Nat) : count (n+1) x =
    count n x + if x.testBit n then 1 else 0 := by
  cases e : x.testBit n <;> simp [count, List.range_succ, e]

theorem count_congr {x y n : Nat}
    (eq : ∀ i, i < n → x.testBit i = y.testBit i) : count n x = count n y := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count_succ, count_succ, eq n (Nat.lt_succ_self n)]
    rw [ih (fun i l => eq i (Nat.lt_succ_of_lt l))]

theorem layer_hit {n x : Nat} (lt : x < 2^n) : (layer n (count n x)).testBit x = true := by
  induction n generalizing x with
  | zero =>
    have e : x = 0 := by simp at lt; exact lt
    subst x
    rfl
  | succ n ih =>
    rw [count_succ, layer, Nat.testBit_or, Bool.or_eq_true]
    by_cases lo : x < 2^n
    · left
      rw [Nat.testBit_lt_two_pow lo]
      exact ih lo
    right
    have le := Nat.le_of_not_lt lo
    have bit := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt le lt
    have eq : count n x = count n (x - 2^n) := by
      apply count_congr
      intro i hi
      rw [← Nat.testBit_two_pow_add_gt hi (x - 2^n), Nat.add_sub_of_le le]
    have hi : x - 2^n < 2^n := by rw [Nat.pow_succ] at lt; omega
    simp only [bit, ite_true, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, eq]
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨le, ih hi⟩

def excluded : List Nat → Nat
  | [] => 0
  | a::A => misses a 16 ||| (1 <<< a) ||| excluded A

theorem excluded_spec {A : List Nat} {x : Nat}
    (g : Good A x) : (excluded A).testBit x = false := by
  obtain ⟨lt, hu, met⟩ := g
  induction A with
  | nil => simp [excluded]
  | cons a A ih =>
    rw [List.mem_cons, not_or] at hu
    have rest := ih hu.2 (fun y h => met y (List.mem_cons_of_mem a h))
    obtain ⟨i, hi, hx, ha⟩ := met a (List.mem_cons_self ..)
    have miss : (misses a 16).testBit x = false := by
      apply Bool.eq_false_iff.mpr
      intro pos
      have := misses_sound lt.1 pos i hi hx
      simp [ha] at this
    have off : Nat.testBit (1 <<< a) x = false := by
      apply Bool.eq_false_iff.mpr
      intro hx1
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero] at hx1
      omega
    simp only [excluded, Nat.testBit_or, miss, off, rest, Bool.or_self]

def marks : List Nat → Nat
  | [] => 0
  | a :: A => (1 <<< a) ||| marks A

theorem marks_hit {xs : List Nat} {x : Nat}
    (b : (marks xs).testBit x = true) : x ∈ xs := by
  induction xs with
  | nil => simp [marks] at b
  | cons a A ih =>
    rw [marks, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero] at b
    apply List.mem_cons.mpr
    exact b.imp (fun h => by omega) ih

def includes (A xs : List Nat) : Bool :=
  let four := layer 16 4
  (four &&& (excluded A ||| marks xs)) == four

theorem includes_sound {A xs : List Nat} (h : includes A xs = true)
    (x : Nat) (g : Good A x) : x ∈ xs := by
  have miss := excluded_spec g
  have hit : (layer 16 4).testBit x = true := by
    rw [← g.1.2]
    exact layer_hit g.1.1
  have eq := congrArg (fun y : Nat => y.testBit x) (eq_of_beq h)
  change ((layer 16 4 &&& (excluded A ||| marks xs))).testBit x = (layer 16 4).testBit x at eq
  rw [Nat.testBit_and, Nat.testBit_or, miss, hit] at eq
  apply marks_hit
  simpa using eq

end Cov
