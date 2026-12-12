import Reflection019
import LiteralAudit
import ExactContract

/-!
# Reflections of six progression-free points

The integer theorem, the prime-field classification and the uniform deletion
theorem have separate statements. Their only shared local proof modules
between the two newer arguments are Packed and PhysicalDeletion. The
collision calculations in Crossing and Uniform.Crossing are distinct.
-/

set_option maxHeartbeats 0 in
theorem Edition019.exceptional_winner_rows :
  ([19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ).map Classification019.winners =
    [[[0, 1, 3, 12, 14, 15]],
     [[0, 1, 3, 4, 11, 16]],
     [[0, 1, 3, 4, 10, 12], [0, 1, 3, 4, 10, 23], [0, 1, 3, 7, 17, 21], [0, 1, 3, 7, 19, 21]],
     [[0, 1, 3, 8, 12, 18]],
     [[0, 1, 3, 4, 10, 23], [0, 1, 3, 4, 12, 18]],
     [[0, 1, 3, 4, 11, 20], [0, 1, 3, 4, 11, 25], [0, 1, 3, 4, 13, 19], [0, 1, 3, 7, 25, 39], [0, 1, 3, 9, 13, 36], [0, 1, 3, 9, 23, 39]],
     [[0, 1, 3, 4, 10, 26], [0, 1, 3, 4, 10, 30], [0, 1, 3, 9, 13, 29], [0, 1, 3, 15, 18, 24]],
     [[0, 1, 3, 4, 10, 28], [0, 1, 3, 8, 12, 26], [0, 1, 3, 19, 39, 41]],
     [[0, 1, 3, 7, 9, 12], [0, 1, 4, 6, 9, 10], [0, 2, 3, 7, 8, 10], [0, 2, 5, 6, 9, 11], [0, 1, 3, 4, 11, 31], [0, 1, 3, 9, 13, 29], [0, 1, 3, 9, 13, 36], [0, 1, 3, 13, 29, 49]],
     [[0, 1, 3, 7, 9, 12], [0, 1, 4, 6, 9, 10], [0, 2, 3, 7, 8, 10], [0, 2, 5, 6, 9, 11], [0, 1, 3, 9, 32, 44], [0, 1, 3, 17, 22, 28]],
     [[0, 1, 3, 7, 9, 12], [0, 1, 4, 6, 9, 10], [0, 2, 3, 7, 8, 10], [0, 2, 5, 6, 9, 11], [0, 1, 3, 9, 13, 38]],
     [[0, 1, 3, 7, 9, 12], [0, 1, 4, 6, 9, 10], [0, 2, 3, 7, 8, 10], [0, 2, 5, 6, 9, 11], [0, 1, 3, 21, 26, 36]]] := by
  decide +kernel
