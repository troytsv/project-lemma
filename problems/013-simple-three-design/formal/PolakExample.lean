import LeeEncoding
import Mathlib.Data.Fin.VecNotation

namespace Design16.PolakExample

/-- The rows of Polak's matrix (8.13), their negatives, and the zero word. -/
def word (x : Fin 15) (j : Fin 7) : Fin 5 :=
  let r := (x.val + j.val) % 7
  let a : Fin 5 := if r = 0 then 0 else if r = 1 ∨ r = 2 ∨ r = 4 then 1 else 3
  if x.val < 7 then a else if x.val < 14 then 0 - a else 0

/-- Recover the six-sets by taking adjacent symbol classes in each coordinate. -/
def blocks : Finset (Finset (Fin 15)) := LeeEncoding.blocks (fun j x => word x j)

/-- The point action consists of two seven-cycles and the fixed zero word. -/
def shift : Equiv.Perm (Fin 15) where
  toFun x := ![1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7, 14] x
  invFun x := ![6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12, 14] x
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem order_seven : (∀ x, ((shift : Fin 15 → Fin 15) ^[7]) x = x) ∧ shift 0 = 1 := by
  decide +kernel

theorem preserves_blocks : blocks.image (fun B => B.map shift.toEmbedding) = blocks := by
  decide +kernel

end Design16.PolakExample
