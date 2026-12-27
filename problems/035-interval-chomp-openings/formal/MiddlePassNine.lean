import Transport

namespace MiddlePass

/-- In order, D from j, E from T. -/
abbrev Word := Fin 9 → Bool

def ok (y : Bool) (w : Word) : Bool :=
  (!y || (!w 1 && !w 2)) &&
  (w 0 || (!w 6 && !w 7 && !w 8)) &&
  (w 1 || (!w 7 && !w 8)) &&
  (w 2 || !w 8)

def hit (i j : Fin 9) : Bool :=
  i == j || (decide (i.val < 3) && decide (6+i.val ≤ j.val))

def remove (w : Word) (i : Fin 9) : Word := fun j => w j && !hit i j

def three (w : Word) : Nat := (w 0).toNat + 2*(w 1).toNat + 4*(w 2).toNat

def six (w : Word) : Nat :=
  (w 3).toNat + 2*(w 4).toNat + 4*(w 5).toNat + 8*(w 6).toNat +
  16*(w 7).toNat + 32*(w 8).toNat

def listed (y : Bool) (w : Word) : Bool :=
  let b := three w
  let t := six w
  if y then
    if b == 0 then [1,2,4,7].contains t else [5,6].contains t
  else match b with
  | 0 | 5 => [1,2,4,7].contains t
  | 1 | 2 | 4 => [5,6].contains t
  | 3 => [1,2,4,7,25,26].contains t
  | 6 => [1,2].contains t
  | _ => [5,6,29,30,45,46,53,54].contains t

def zExit (w : Word) := (w 3 == w 4) && !w 5

def otherExit (w : Word) :=
  (w 3 == w 4) && (if w 0 then w 5 && w 6 else !w 5)

def xExit (w : Word) :=
  (w 3 == w 4) &&
    (if w 1 then (if w 0 then !w 5 && (w 6 == w 7) else w 5)
     else if w 0 then w 5 && w 6 else !w 5)

def alerts (y : Bool) (w : Word) :=
  zExit w || otherExit w || (!y && xExit w)

def pack (a b c d e f g h i : Bool) : Word := fun j =>
  match j.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | 7 => h
  | _ => i

set_option maxHeartbeats 2000000
theorem nine (y : Bool) (w : Word) (h : ok y w) :
    listed y w ↔ ¬alerts y w ∧ ∀ i, w i → ¬listed y (remove w i) := by
  have test : ∀ y a b c d e f g h i : Bool, let t := pack a b c d e f g h i
      ok y t → (listed y t ↔ ¬alerts y t ∧ ∀ j, t j → ¬listed y (remove t j)) := by
    decide +kernel
  have r : pack (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) = w := by
    funext ⟨j,u⟩
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
    | _+9 => omega
  have v := test y (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8)
  dsimp only at v
  rw [r] at v
  exact v h

#print axioms nine

end MiddlePass
