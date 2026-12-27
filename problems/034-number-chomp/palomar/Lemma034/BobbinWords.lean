module

public import Lemma034.LoomMap

@[expose] public section

namespace Chomp.Loom.Bobbin

variable {α β γ : Type}

/-- Cartesian enumeration, allowing repetitions in the output. -/
def batch (f : α → β → γ) (xs : List α) (ys : List β) : List γ :=
  xs.flatMap fun x => ys.map (f x)

theorem batch_length (f : α → β → γ) (xs : List α) (ys : List β) :
    (batch f xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [batch]
  | cons x xs ih =>
    unfold batch at *
    rw [List.flatMap_cons, List.length_append, List.length_map, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem mem_batch (f : α → β → γ) {xs : List α} {ys : List β}
    {x : α} {y : β} (hx : x ∈ xs) (hy : y ∈ ys) : f x y ∈ batch f xs ys :=
  List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

/-- All lists on indices below n of length at most k, including the empty word. -/
def words (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => [] :: batch List.cons (List.range n) (words n k)

theorem words_mem {n k : Nat} (xs : List Nat) (h : xs.length ≤ k)
    (b : ∀ i ∈ xs, i < n) : xs ∈ words n k := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [words]
    | cons => simp at h
  | succ k ih =>
    cases xs with
    | nil => exact List.mem_cons_self
    | cons i xs =>
      rw [List.length_cons] at h
      exact List.mem_cons.mpr (.inr (mem_batch List.cons
        (List.mem_range.mpr (b i List.mem_cons_self))
        (ih xs (Nat.le_of_succ_le_succ h) (fun j hj => b j (List.mem_cons_of_mem _ hj)))))

theorem words_length (n k : Nat) : (words n k).length ≤ (n+1)^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words, List.length_cons, batch_length, List.length_range, Nat.pow_succ,
      Nat.mul_succ, Nat.mul_comm ((n+1)^k)]
    exact Nat.add_le_add (Nat.mul_le_mul_left n ih) (Nat.pow_pos (Nat.succ_pos n))

/-- Starting at s, skip at most one number for each item of the forbidden list. -/
def skip (s : Nat) (xs : List Nat) : Nat → Nat
  | 0 => s
  | k+1 => if s ∈ xs then skip (s+1) (xs.erase s) k else s

theorem skip_spec (s : Nat) (xs : List Nat) (k : Nat) (budget : xs.length ≤ k) :
    s ≤ skip s xs k ∧ skip s xs k ≤ s + xs.length ∧ skip s xs k ∉ xs := by
  induction k generalizing s xs with
  | zero =>
    cases xs with
    | nil => simp [skip]
    | cons => simp at budget
  | succ k ih =>
    rw [skip]
    split
    next h =>
      have pos := List.length_pos_of_mem h
      have len := List.length_erase_of_mem h
      obtain ⟨lo,hi,absent⟩ := ih (s+1) (xs.erase s) (by omega)
      have ne : skip (s+1) (xs.erase s) k ≠ s := by omega
      exact ⟨by omega, by omega, fun e => absent ((List.mem_erase_of_ne ne).mpr e)⟩
    next h => exact ⟨Nat.le_refl _, Nat.le_add_right _ _, h⟩

end Chomp.Loom.Bobbin
