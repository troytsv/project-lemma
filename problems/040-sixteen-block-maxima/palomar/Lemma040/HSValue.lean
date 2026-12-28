module

public import Lemma040.HSPay
public import Lemma040.Plane

@[expose] public section

namespace Cov.HighSuffix
set_option autoImplicit false

/-- Label i is bit i and pays the entry at index i. -/
def value (p : List Nat) (x : Nat) : Nat :=
  ((List.range 16).map (fun i => if x.testBit i then p[i]?.getD 0 else 0)).sum

private theorem tally_range (x : Nat) (t : List Nat) :
    Column.tally x t = ((List.range t.length).map
      (fun i => if x.testBit i then t.reverse[i]?.getD 0 else 0)).sum := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [Column.tally, ih, List.length_cons, List.reverse_cons, List.range_succ,
      List.map_append, List.sum_append_nat]
    congr 1
    · apply congrArg (fun l : List Nat => l.sum)
      apply List.map_congr_left
      intro i hi
      rw [List.getElem?_append_left (by simpa using hi)]
    · have last : (t.reverse ++ [a])[t.length]?.getD 0 = a := by
        rw [List.getElem?_append_right (by simp)]
        simp
      simp only [List.map_cons, List.map_nil, List.sum_singleton, last]

theorem cost_eq_value {p : List Nat} (len : p.length = 16) :
    Column.cost p = value p := by
  funext x
  rw [Column.cost, tally_range, List.length_reverse, len, List.reverse_reverse, value]

theorem count_eq (x : Nat) : Column.count x = Cov.count 16 x := by
  have units (n : Nat) : Column.tally x (List.replicate n 1) = Cov.count n x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, Column.tally, List.length_replicate, ih, Cov.count_succ]
  rw [Column.count, Column.cost, List.reverse_replicate, units]

structure Literal (A p : List Nat) (b g : Nat) : Prop where
  len : p.length = 16
  base : ∀ x < 2^16, 4 ≤ Cov.count 16 x → (∀ a ∈ A, Cov.Meets x a) → b ≤ value p x
  listed : ∀ x ∈ A, b + g ≤ value p x
  credit : A.length * b + 11 * g ≤ (A.map (value p)).sum
  strict : 1440 * p.sum < 4920 * b + 1968 * g

theorem literal {A p : List Nat} {b g : Nat} (good : Heavy.HighSuffix.Facts A p b g) :
    Literal A p b g := by
  obtain ⟨len, base, listed, credit, strict⟩ := good
  rw [cost_eq_value len] at base listed credit
  refine ⟨len, ?_, listed, credit, strict⟩
  intro x hx size hits
  exact base x hx ((count_eq x).symm ▸ size) hits

end Cov.HighSuffix
