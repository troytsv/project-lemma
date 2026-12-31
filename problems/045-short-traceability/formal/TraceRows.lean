import TracePhysical
import TraceMaxima
import TraceCutoff

/- The pairs of rows in the nine-letter example are in column order.
   The ten-letter version keeps each old letter and appends 99999. -/
namespace ShortTrace.Rows
set_option autoImplicit false

private def row (a b c d e : Fin 9) : Word 5 9 := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

def nine : Code 5 9 :=
  [row 0 1 1 1 1, row 0 2 2 2 2,
   row 1 0 3 3 3, row 2 0 4 4 4,
   row 3 3 0 5 5, row 4 4 0 6 6,
   row 5 5 5 0 7, row 6 6 6 0 8,
   row 7 7 7 7 0, row 8 8 8 8 0]

def ten : Code 5 10 :=
  (nine.map (fun x i => (x i).castSucc)) ++ [(fun _ => 9)]

local instance {q : Nat} : DecidableEq (Word 5 q) := fun x y =>
  decidable_of_iff (∀ i, x i = y i) ⟨fun h => funext h, fun h i => congrFun h i⟩

theorem at_nine : Cutoff.Largest 3 nine ∧ NoConstant nine ∧ nine.length = 10 := by
  have s : Single nine := by unfold Single Mark; decide +kernel
  have tr : Traces nine 3 := single_sufficient (by decide) s
  refine ⟨⟨by decide +kernel,tr,?_⟩,?_,rfl⟩
  · intro C nd hc
    exact (secondMaximum 3 9 (by decide) (by decide)).1 C nd hc True.intro
  · unfold NoConstant ConstantAt
    decide +kernel

theorem at_ten :
    ten.Nodup ∧ NoConstant ten ∧ Traces ten 3 ∧ ten.length = 11 ∧
    (∀ B : Code 5 10, B.Nodup → Traces B 3 → NoConstant B → B.length ≤ ten.length) ∧
    Cutoff.Largest 3 (Letters.book 9) ∧ (Letters.book 9).length = 12 := by
  have s : Single ten := by unfold Single Mark; decide +kernel
  have tr : Traces ten 3 := single_sufficient (by decide) s
  obtain ⟨nd,sz,_,_,good,_⟩ := Letters.baseline
  refine ⟨by decide +kernel,?_,tr,by decide +kernel,?_,⟨nd,good,?_⟩,sz⟩
  · unfold NoConstant ConstantAt
    decide +kernel
  · intro C d h free
    exact (noConstantMaximum 3 10 (by decide) (by decide)).1 C d h free
  · intro C d h
    exact (secondMaximum 3 10 (by decide) (by decide)).1 C d h True.intro

end ShortTrace.Rows
