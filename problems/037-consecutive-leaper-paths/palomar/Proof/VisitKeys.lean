/- Coordinates for the obstruction. The exterior key retains the column
   and folds two rows together. Their tones differ, so a family fixes the row. -/
module

public import Proof.Tickets
public import Proof.Balance

@[expose] public section

namespace Thin.Loss
open Zebra Fold

variable {r d n : ℕ} {a : Int} {p q : Dot} {x y : Cell (3*r+1) n}

def MarkAt (a : Int) (p : Dot) (x : Cell (3*r+1) n) :=
  (x.1.val : Int) = (r : Int)+p.1 ∧ (x.2.val : Int) = col r a p

def AuxAt (a : Int) (q : Dot) (x : Cell (3*r+1) n) :=
  ((x.1.val : Int) = q.1 ∨ (x.1.val : Int) = q.1+2*(r : Int)+1) ∧
  (x.2.val : Int) = (r : Int)+q.2 ∧ (tone x : Int)+a=1

theorem mark_cell (hn : n=3*r+1+d) (hp : ink r d a p) :
    ∃ x : Cell (3*r+1) n, MarkAt a p x := by
  unfold ink at hp
  have b : 0≤col r a p ∧ col r a p < (n : Int) := by
    unfold col
    split <;> omega
  refine ⟨(⟨((r : Int)+p.1).toNat,by omega⟩,⟨(col r a p).toNat,by omega⟩),?_⟩
  simp only [MarkAt]
  omega

theorem MarkAt.data (u : MarkAt a p x) (ha : 0≤a ∧ a≤1) (hp : ink r d a p) :
    Middle x ∧ (tone x : Int)=a ∧ outer r d x.2.val := by
  have v : (p.1+col r a p)%2=a := by
    unfold col
    split <;> omega
  obtain ⟨i,j⟩ := u
  obtain ⟨_,_,_,_,o⟩ := hp
  refine ⟨by unfold Middle; omega,by unfold tone; omega,?_⟩
  rwa [j]

theorem MarkAt.cell (u : MarkAt a p x) (v : MarkAt a p y) : x=y := by
  unfold MarkAt at u v
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem MarkAt.index (u : MarkAt a p x) (v : MarkAt a q x)
    (hr : 3≤r) (hd : d=1 ∨ d=2) (hp : ink r d a p) (hq : ink r d a q) : p=q := by
  unfold ink at hp hq
  obtain ⟨ip,jp⟩ := u
  obtain ⟨iq,jq⟩ := v
  refine Prod.ext (by omega) ?_
  unfold col at jp jq
  split_ifs at jp jq <;> omega

theorem aux_cell (hn : n=3*r+1+d) (out : ¬ Middle y) (shade : (tone y : Int)+a=1) :
    ∃ q : Dot, Key r ((r : Int)+d) q ∧ AuxAt a q y := by
  have hy := y.1.isLt
  have hx := y.2.isLt
  unfold Middle at out
  by_cases h : y.1.val<r
  · refine ⟨((y.1.val : Int),(y.2.val : Int)-r),?_,?_⟩
    · simp only [Key]; omega
    exact ⟨.inl rfl,by dsimp;omega,shade⟩
  refine ⟨((y.1.val : Int)-2*(r : Int)-1,(y.2.val : Int)-r),?_,?_⟩
  · simp only [Key]; omega
  exact ⟨.inr (by dsimp;omega),by dsimp;omega,shade⟩

theorem AuxAt.cell (u : AuxAt a q x) (v : AuxAt a q y) : x=y := by
  unfold AuxAt tone at u v
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem AuxAt.index (u : AuxAt a p x) (v : AuxAt a q x)
    (hp : Key r ((r : Int)+d) p) (hq : Key r ((r : Int)+d) q) : p=q := by
  unfold AuxAt at u v
  unfold Key at hp hq
  exact Prod.ext (by omega) (by omega)

theorem visit_leg (_hp : ink r d a p) (hq : Key r ((r : Int)+d) q)
    (u : MarkAt a p x) (v : AuxAt a q y) (jump : Leap r x y) : Leg r a p q := by
  obtain ⟨i,j⟩ := u
  obtain ⟨k,l,_⟩ := v
  unfold Key at hq
  unfold Leap Gap at jump
  unfold Leg
  omega

end Thin.Loss
