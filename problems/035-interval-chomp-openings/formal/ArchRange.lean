import ArchWords
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
open Pins

def hasPoint (l : List Ink) (x : Nat) := ∃ i∈l,x=i.x

theorem withMore {l m : List Ink} : hasPoint (l++m) x ↔ hasPoint l x ∨ hasPoint m x := by
  simp only [hasPoint,List.mem_append,or_and_right,exists_or]

theorem belowPts :
    hasPoint (below a k j) x ↔
      (2*a≤x ∧ x≤2*a+j) ∨ (3*a≤x ∧ x≤3*a+j) ∨
      (2*a+k<x ∧ x≤2*a+k+j) ∨ (3*a+k<x ∧ x≤3*a+k+j) ∨ x=4*a := by
  induction j with
  | zero => simp [below,base,hasPoint];omega
  | succ j ih =>
    rw [below,withMore,ih]
    simp [hasPoint,row];omega

theorem extraPts :
    hasPoint (extra a n j) x ↔
      (2*a+n<x ∧ x≤2*a+n+j) ∨ (3*a+n<x ∧ x≤3*a+n+j) := by
  induction j with
  | zero => simp [extra,hasPoint]
  | succ j ih =>
    rw [extra,withMore,ih]
    simp [hasPoint,tail];omega

theorem between (s : Size a c k n) {w : List Tile} (m : Printed w (line a k n)) :
    active w x ↔ 2*a≤x ∧ x≤4*a := by
  have v : active w x ↔ hasPoint (line a k n) x := by
    constructor
    · rintro ⟨u,f,d,h⟩
      obtain ⟨i,e,_,z⟩:=found m f d
      exact ⟨i,e,h.trans z⟩
    rintro ⟨i,e,rfl⟩; exact placed m e
  rw [v,line,withMore,extraPts,belowPts]
  obtain ⟨_,_,_,_,_⟩:=s
  omega
#print axioms between
end
end Current.Wide.Arch

