module

public import Lemma039.Stack
public import Lemma039.Checks

@[expose] public section

open Finset
namespace LatinGrid

/-- Literal rank of a symbol on a row of the combined sample. -/
def letter {a b k n : ℕ} (e : Fin k ≃ GroupIndex a b)
    (z : Choices a b n) (i : Fin k) (x : Fin n) : ℕ :=
  Sum.elim (tier (z.1 x)) (tier (z.2 x)) (e i)

theorem stack_position {a b k n : ℕ} (e : Fin k ≃ GroupIndex a b)
    (z : Choices a b n) (i : Fin k) (x : Fin n) :
    ((stack e z i x).val : ℚ) =
      ∑ y, if letter e z i y < letter e z i x + (if y < x then 1 else 0)
           then (1:ℚ) else 0 := by
  unfold letter stack
  cases e i with
  | inl j => exact sorted_val (fun t => tier (z.1 t) j) x
  | inr j => exact sorted_val (fun t => tier (z.2 t) j) x

theorem singleton_positions (n : ℕ) (f : Draw 1 n) (j : ZMod 1) (x : Fin n) :
    placed f j x = x := by
  have r (z : Fin n) : tier (f z) j = 0 := Nat.eq_zero_of_le_zero
    (Nat.le_of_lt_succ (tier_lt _ _))
  apply Fin.ext
  change #(earlier (fun z => tier (f z) j) x) = _
  have e : earlier (fun z => tier (f z) j) x = Iio x := by
    ext z
    simp [earlier,key,r]
  rw [e,Fin.card_Iio]

theorem raw_repeats (e : Fin 2 ≃ GroupIndex 1 1)
    (z : Choices 1 1 10) (x : Fin 10) :
    stack e z 0 x = stack e z 1 x := by
  have h (i : Fin 2) : stack e z i x = x := by
    unfold stack
    cases e i <;> exact singleton_positions _ _ _ _
  rw [h,h]

theorem six_path :
    List.map (fun j : ZMod 6 => will (j*1)) [0,1,2,3,4,5] = [0,2,4,5,3,1] ∧
    List.map (fun j : ZMod 6 => will (j*2)) [0,1,2,3,4,5] = [0,4,3,0,4,3] := by
  decide

theorem tie_count :
    (sorted (fun _ : Fin 2 => 0) 0).val = 0 ∧
    (sorted (fun _ : Fin 2 => 0) 1).val = 1 ∧
    (#{y : Fin 2 | (fun _ : Fin 2 => (0:ℕ)) y < 0}) = 0 := by
  change #(earlier (fun _ : Fin 2 => 0) 0) = 0 ∧
    #(earlier (fun _ : Fin 2 => 0) 1) = 1 ∧ _
  decide

end LatinGrid
