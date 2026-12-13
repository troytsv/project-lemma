module

public import Count

/-!
# Longest zebra paths on six-row boards

A path lists distinct cells in visit order. Consecutive cells differ by two
rows and three columns or by three rows and two columns. Endpoints are free.
All coordinates start at zero. The midpoint claims use visit numbers starting
at one. Mark rows two and three, and also the cells of rows one and four
whose column modulo four is two or three.
-/

@[expose] public section

namespace Zebra024Comparator

/-- The exact attainable visit counts on both orientations, including the empty path. -/
theorem sizes :
  ∀ n m : ℕ,
    ((∃ f : Fin m → Fin 6 × Fin n,
      Function.Injective f ∧
        ∀ a b : Fin m, a.val + 1 = b.val →
          ((f a).1.val - ((f b).1.val : ℤ)) ^ 2 + ((f a).2.val - ((f b).2.val : ℤ)) ^ 2 = 13) ↔ m ≤ (if n < 14 then
        (#[0, 1, 1, 2, 5, 26, 31, 36, 41, 48, 56, 62, 68, 74] : Array ℕ)[n]?.getD 0
      else (if n % 4 = 2 then 6 * n - 4 else 6 * n - 3))) ∧
    ((∃ f : Fin m → Fin n × Fin 6,
      Function.Injective f ∧
        ∀ a b : Fin m, a.val + 1 = b.val →
          ((f a).1.val - ((f b).1.val : ℤ)) ^ 2 + ((f a).2.val - ((f b).2.val : ℤ)) ^ 2 = 13) ↔ m ≤ (if n < 14 then
        (#[0, 1, 1, 2, 5, 26, 31, 36, 41, 48, 56, 62, 68, 74] : Array ℕ)[n]?.getD 0
      else (if n % 4 = 2 then 6 * n - 4 else 6 * n - 3))) :=
  ReadSix.sizes

/-- Fourteen is the least width from which the two residue formulas always hold. -/
theorem onset :
  IsLeast {k : ℕ | ∀ n ≥ k, ∀ m : ℕ,
    (∃ f : Fin m → Fin 6 × Fin n,
      Function.Injective f ∧
        ∀ a b : Fin m, a.val + 1 = b.val →
          ((f a).1.val - ((f b).1.val : ℤ)) ^ 2 + ((f a).2.val - ((f b).2.val : ℤ)) ^ 2 = 13) ↔ m ≤ (if n % 4 = 2 then 6 * n - 4 else 6 * n - 3)} 14 :=
  SixRow.onset

/-- In the four-omission class the bound is attained from width ten. -/
theorem realized :
  ∀ n : ℕ, 10 ≤ n → n % 4 = 2 →
    (∃ f : Fin (6 * n - 4) → Fin 6 × Fin n,
      Function.Injective f ∧
        ∀ a b : Fin (6 * n - 4), a.val + 1 = b.val →
          ((f a).1.val - ((f b).1.val : ℤ)) ^ 2 + ((f a).2.val - ((f b).2.val : ℤ)) ^ 2 = 13) :=
  ReadSix.realized

/-- Marks occupy the even visits through the midpoint and the odd visits afterwards. -/
theorem schedule :
  ∀ n : ℕ, n % 4 = 2 → ∀ f : Fin (6 * n - 4) → Fin 6 × Fin n,
    (Function.Injective f ∧
        ∀ a b : Fin (6 * n - 4), a.val + 1 = b.val →
          ((f a).1.val - ((f b).1.val : ℤ)) ^ 2 + ((f a).2.val - ((f b).2.val : ℤ)) ^ 2 = 13) →
    ∀ i : Fin (6 * n - 4),
    (((f i).1.val = 2 ∨ (f i).1.val = 3) ∨
       (((f i).1.val = 1 ∨ (f i).1.val = 4) ∧ (f i).2.val % 4 ≥ 2)) ↔
      if i.val + 1 ≤ 3 * n - 2 then (i.val + 1) % 2 = 0 else (i.val + 1) % 2 = 1 :=
  ReadSix.schedule

/-- Exactly the middle jump has two marked ends. -/
theorem middle :
  ∀ n : ℕ, n % 4 = 2 → ∀ f : Fin (6 * n - 4) → Fin 6 × Fin n,
    (Function.Injective f ∧
        ∀ a b : Fin (6 * n - 4), a.val + 1 = b.val →
          ((f a).1.val - ((f b).1.val : ℤ)) ^ 2 + ((f a).2.val - ((f b).2.val : ℤ)) ^ 2 = 13) →
    ∀ i j : Fin (6 * n - 4), j.val = i.val + 1 →
    ((((f i).1.val = 2 ∨ (f i).1.val = 3) ∨
       (((f i).1.val = 1 ∨ (f i).1.val = 4) ∧ (f i).2.val % 4 ≥ 2)) ∧
    (((f j).1.val = 2 ∨ (f j).1.val = 3) ∨
       (((f j).1.val = 1 ∨ (f j).1.val = 4) ∧ (f j).2.val % 4 ≥ 2)) ↔ i.val + 1 = 3 * n - 2) :=
  ReadSix.middle

/-- The middle jump joins a middle row to a marked cell in the second or fifth row. -/
theorem joinRows :
  ∀ {n m : ℕ}, n % 4 = 2 → m = 6 * n - 4 →
    ∀ {f : Fin m → Fin 6 × Fin n}, (Function.Injective f ∧
        ∀ a b : Fin m, a.val + 1 = b.val →
          ((f a).1.val - ((f b).1.val : ℤ)) ^ 2 + ((f a).2.val - ((f b).2.val : ℤ)) ^ 2 = 13) →
    ∀ i j : Fin m, i.val + 1 = j.val →
    ((((f i).1.val = 2 ∨ (f i).1.val = 3) ∧
       ((f j).1.val = 1 ∨ (f j).1.val = 4) ∧ 2 ≤ (f j).2.val % 4) ∨
    (((f j).1.val = 2 ∨ (f j).1.val = 3) ∧
       ((f i).1.val = 1 ∨ (f i).1.val = 4) ∧ 2 ≤ (f i).2.val % 4) ↔ j.val = 3 * n - 2) :=
  SixCenter.joinRows

/-- Each inserted twelve-column strip permits 136 choices with common endpoints and support. -/
theorem many :
  ∀ n : ℕ, 20 ≤ n →
    ∃ paths : (Fin ((n - 20) / 12) → Fin 136) → List (ℕ × ℕ),
      Function.Injective paths ∧
      (∀ u, (paths u).length = (if n % 4 = 2 then 6*n - 4 else 6*n - 3) ∧
        (paths u).head? = some (1, 0) ∧ (paths u).Nodup ∧
        (∀ cell ∈ paths u, cell.1 < 6 ∧ cell.2 < n) ∧
        ∀ i : ℕ, ∀ h : i+1 < (paths u).length,
          (((paths u)[i]'(Nat.lt_trans (Nat.lt_succ_self i) h)).1 - (((paths u)[i+1]'h).1 : ℤ))^2 +
          (((paths u)[i]'(Nat.lt_trans (Nat.lt_succ_self i) h)).2 - (((paths u)[i+1]'h).2 : ℤ))^2 = 13) ∧
      ∀ u v, (paths u).getLast? = (paths v).getLast? ∧
        ∀ cell, cell ∈ paths u ↔ cell ∈ paths v :=
  Weave.many

end Zebra024Comparator
