module

public import Proof.Ribbon

@[expose] public section

namespace Thin.Cord.Two
open Fold
open ThinWrap (diag)
open ThinWrap.Peel (Rope point)

def upper (r : Int) (p : Dot) :=
  dots 0 0 1 (r+3) (2*r) p ∨ p = (2,r+2)

def lower (r : Int) (p : Dot) :=
  dots 0 2 r (r+3) (2*r) p ∧ (p.2 ≠ 2*r ∨ p.1 ≤ 4)

/-- Read the first two rows from right to left, then descend to the left edge. -/
theorem across {r : Int} (hr : 4 ≤ r) (he : r%2=0) :
    Chain r 0 (upper r) (mesh r 0 2 (r+2) (2*r)) (0,2*r) (2,r+2) := by
  have row : Rope (dots 0 0 1 (r+3) (2*r)) (1,r+3) (0,2*r) := by
    refine flatDots (l:=0) ?_ ?_ rfl rfl
    all_goals simp only [dots,box,same] <;> omega
  have path : Rope (upper r) (0,2*r) (2,r+2) := by
    refine row.reverse.join (point (2,r+2)) ?_ ?_
    · rintro ⟨i,j⟩
      simp only [dots,box,Prod.mk.injEq]
      omega
    simp only [diag]
    omega
  refine ribbon path ?_ r
  rintro ⟨i,j⟩
  simp only [upper,dots,box,same,Prod.mk.injEq]
  omega

/-- At r = 4 the translated rectangle consists only of (3,7).
    Both right-edge attachments still give distinct steps. -/
theorem around {r : Int} (hr : 4 ≤ r) (he : r%2=0) :
    Chain r 0 (lower r) (mesh r 2 r (r+3) (2*r)) (2,2*r) (4,2*r) := by
  have seed := ThinWrap.Peel.peel 0 (r-3) (by omega) (by omega)
  have middle : Rope (dots 0 2 r (r+3) (2*r-1))
      (0+1+2,0+(r-3)-1+(r+3))
      (ThinWrap.Peel.endRow 0 (r-3)+2,0+(r-3)-1+(r+3)) := by
    refine seed.transform (fun p => (p.1+2,p.2+(r+3)))
      (fun p => (p.1-2,p.2-(r+3))) ?_ ?_ ?_ ?_
    · intro p
      apply Prod.ext <;> omega
    · intro p
      apply Prod.ext <;> omega
    · intro p
      simp only [ThinWrap.Peel.box,dots,box,same]
      omega
    intro p q d
    simp only [diag] at d ⊢
    omega
  have attached := (point (2,2*r)).join middle (by
    rintro ⟨i,j⟩
    simp only [dots,box,Prod.mk.injEq]
    omega) (by simp only [diag]; omega)
  have both := attached.join (point (4,2*r)) (by
    rintro ⟨i,j⟩
    simp only [dots,box,Prod.mk.injEq]
    omega) (by
    simp only [diag,ThinWrap.Peel.endRow]
    split <;> omega)
  have path : Rope (lower r) (2,2*r) (4,2*r) := by
    refine both.same ?_ rfl rfl
    rintro ⟨i,j⟩
    simp only [lower,dots,box,same,Prod.mk.injEq]
    omega
  exact ribbon path (fun _ hp => hp.1) r

end Thin.Cord.Two
