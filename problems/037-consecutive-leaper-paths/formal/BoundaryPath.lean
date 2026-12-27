module

public import CompareAll

@[expose] public section
namespace BoundaryPath
open Absolute

/-- Number the original visits from 1 to 96. -/
def listed (k : ℕ) : Cell 3 12 :=
  let z := Thin.Bonus3.witness.x (k-1)
  (⟨z/12%10,by omega⟩,⟨z%12,by omega⟩)

def old (i : Fin 96) : Cell 3 12 := listed (i.val+1)
def changed (i : Fin 96) : Cell 3 12 :=
  let j := i.val+1
  if j ≤ 24 then listed (32-j)
  else if j=25 then (1,1)
  else if j=26 then listed 2
  else if j≤30 then listed (34-j)
  else if j=31 then (0,0)
  else listed j

def key (x : Cell 3 12) :=
  Thin.WalkCode.digit Thin.Bonus3.witness.index (12*x.1.val+x.2.val)+1

def newKey (x : Cell 3 12) :=
  let k := key x
  if x=(1,1) then 25
  else if x=(0,0) then 31
  else if 8≤k ∧ k≤31 then 32-k
  else if k=2 then 26
  else if 4≤k ∧ k≤7 then 34-k
  else k

private theorem accepted (f : Fin 96 → Cell 3 12) (num : Cell 3 12 → ℕ)
    (back : ∀ i, num (f i)=i.val+1)
    (step : ∀ i, i.val+1<96 → Adjacent (f i) (f (Thin.turn i))) :
    Path f := by
  constructor
  · intro i j e
    have b := back i
    rw [e,back] at b
    exact Fin.ext (by omega)
  intro i j t
  have eq : Thin.turn i=j := Fin.ext ((Thin.turn_val i (by omega)).trans t.symm)
  exact eq ▸ step i (by omega)

/-- The modified path can start at the right-hand boundary site (7,7).
    Both paths continue to use the same two crossings of the inner ring. -/
theorem two_paths :
    Path old ∧ Path changed ∧ old 0=(7,9) ∧ changed 0=(7,7) ∧
    old 30=(7,7) ∧ old 31=(4,3) ∧ changed 30=(0,0) ∧ changed 31=(4,3) ∧
    old 21=(4,1) ∧ old 22=(1,5) ∧ old 25=(4,9) ∧ old 26=(7,5) ∧
    changed 4=(7,5) ∧ changed 5=(4,9) ∧ changed 8=(1,5) ∧ changed 9=(4,1) := by
  refine ⟨accepted old key ?_ ?_,accepted changed newKey ?_ ?_,?_⟩
  · decide +kernel
  · unfold Adjacent distance;decide +kernel
  · decide +kernel
  · unfold Adjacent distance;decide +kernel
  decide +kernel

end BoundaryPath
