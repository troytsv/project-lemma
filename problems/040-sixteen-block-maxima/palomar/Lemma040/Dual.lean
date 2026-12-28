module

public import Init

@[expose] public section

namespace Cov

def coeff (x y : Nat) : Nat := ((List.range 16).filter (fun i => x.testBit i && y.testBit i)).length - 1

def Primal (A : List Nat) (w : Nat → Nat) (s : Nat) : Prop :=
  ∀ x ∈ A, (A.map (fun y => coeff x y * w y)).sum ≤ 3*s

-- Multiply each original row by the corresponding entry of ys. The column
-- indexed by x includes its diagonal term, even when the primal weight is zero.
def column : List Nat → List Nat → Nat → Nat
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | _ :: B, 0 :: ys, x => column B ys x
  | y :: B, (a+1) :: ys, x => coeff y x * (a+1) + column B ys x

def dual (p q : Nat) (A : List Nat) (d : Nat) (ys : List Nat) : Bool :=
  decide (0 < d) &&
    (decide (A.length = ys.length) &&
      (decide (3*q*ys.sum ≤ p*d) &&
        A.all (fun x => decide (d ≤ column A ys x))))

theorem column_cons (y a : Nat) (B ys : List Nat) (x : Nat) :
    column (y :: B) (a :: ys) x = coeff y x * a + column B ys x := by
  cases a with
  | zero => simp [column]
  | succ => rfl

private theorem zeroes (A : List Nat) : (A.map (fun _ => (0 : Nat))).sum = 0 := by
  induction A with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]

private theorem split_row (A : List Nat) (w g : Nat → Nat) (a y : Nat) :
    (A.map (fun x => (coeff y x * a + g x) * w x)).sum =
      a * (A.map (fun x => coeff y x * w x)).sum +
      (A.map (fun x => g x * w x)).sum := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul,
        Nat.mul_comm (coeff y x) a, Nat.mul_assoc, Nat.add_add_add_comm]

private theorem above (A : List Nat) (w : Nat → Nat) (s : Nat) (B ys : List Nat)
    (hw : ∀ y ∈ B, (A.map (fun x => coeff y x * w x)).sum ≤ 3*s) :
    (A.map (fun x => column B ys x * w x)).sum ≤ ys.sum * (3*s) := by
  induction B generalizing ys with
  | nil => simp only [column, Nat.zero_mul, zeroes, Nat.zero_le]
  | cons y B ih =>
    cases ys with
    | nil => simp only [column, Nat.zero_mul, zeroes, Nat.zero_le]
    | cons a ys =>
      simp only [column_cons]
      rw [split_row A w (column B ys) a y, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left a (hw y (.head _)))
        (ih ys (fun z hz => hw z (.tail y hz)))

private theorem below (A : List Nat) (w f : Nat → Nat) (d : Nat)
    (hf : ∀ x ∈ A, d ≤ f x) :
    d * (A.map w).sum ≤ (A.map (fun x => f x * w x)).sum := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, Nat.mul_add, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (hf x (.head _)))
      (ih (fun y hy => hf y (.tail x hy)))

theorem dual_sound {p q : Nat} {A : List Nat} {d : Nat} {ys : List Nat}
    (b : dual p q A d ys = true) (w : Nat → Nat) (s : Nat) (hw : Primal A w s) :
    q * (A.map w).sum ≤ p*s := by
  simp only [dual, Bool.and_eq_true_iff, List.all_eq_true, decide_eq_true_eq] at b
  obtain ⟨hd, _, budget, cover⟩ := b
  have h := Nat.le_trans (below A w (column A ys) d cover) (above A w s A ys hw)
  refine Nat.le_of_mul_le_mul_left ?_ hd
  calc
    d * (q * (A.map w).sum) = q * (d * (A.map w).sum) := Nat.mul_left_comm _ _ _
    _ ≤ q * (ys.sum * (3*s)) := Nat.mul_le_mul_left _ h
    _ = 3*q*ys.sum*s := by
      rw [Nat.mul_left_comm ys.sum 3 s, Nat.mul_left_comm q 3,
          ← Nat.mul_assoc, ← Nat.mul_assoc]
    _ ≤ p*d*s := Nat.mul_le_mul_right _ budget
    _ = d * (p*s) := by rw [Nat.mul_comm p d, Nat.mul_assoc]

end Cov
