module

public import Proof.CoordinatesTwo

@[expose] public section
namespace Thin.Loss
open Fold Crown
variable {r a i j k l : Int} {c d : Corner} {p q : Dot}

def markC (r : Int) (c : Corner) (k i : Int) : Dot :=
  (Crown.flip r c.1 k,Crown.flip (r+1) c.2 i)
def auxC (r : Int) (c : Corner) (l j : Int) : Dot :=
  (Crown.flip (r-1) c.1 l,Crown.flip (r+2) c.2 j)
def live (r a : Int) (c : Corner) :=
  (Crown.flip r c.1 0 + (if c.2 then r else 0))%2=a

theorem adjH (r : Int) (c : Corner) (k i : Int) :
    H (markC r c k i) = atC r c false (2*k) (2*i-1) := by
  obtain ⟨s,t⟩ := c
  cases s <;> cases t <;> simp [atC,Crown.flip,H,markC] <;> omega

theorem adjV (r : Int) (c : Corner) (l j : Int) :
    Vsite (auxC r c l j) = atC r c false (2*l+1) (2*j-2) := by
  obtain ⟨s,t⟩ := c
  cases s <;> cases t <;> simp [atC,Crown.flip,Vsite,auxC] <;> omega

theorem mark_eq {i' k' : Int} :
    markC r c k i=markC r c k' i' ↔ k=k' ∧ i=i' := by
  obtain ⟨s,t⟩ := c
  cases s <;> cases t <;> simp [markC,Crown.flip]

theorem key_eq {j' l' : Int} :
    auxC r c l j=auxC r c l' j' ↔ l=l' ∧ j=j' := by
  obtain ⟨s,t⟩ := c
  cases s <;> cases t <;> simp [auxC,Crown.flip]

theorem pickM (r : Int) (c : Corner) (p : Dot) : ∃ k i, p=markC r c k i := by
  exact ⟨Crown.flip r c.1 p.1,Crown.flip (r+1) c.2 p.2,by
    simp only [markC,Crown.flip,Prod.ext_iff];split <;> split <;> omega⟩

theorem pickV (r : Int) (c : Corner) (p : Dot) : ∃ l j, p=auxC r c l j := by
  exact ⟨Crown.flip (r-1) c.1 p.1,Crown.flip (r+2) c.2 p.2,by
    simp only [auxC,Crown.flip,Prod.ext_iff];split <;> split <;> omega⟩

theorem onInk : inked r 2 (markC r c k i) ↔ 0≤k ∧ k≤r ∧ 1≤i ∧ i≤r := by
  simp only [inked,markC,Crown.flip];split <;> split <;> omega

theorem onDia : diamond r (auxC r c l j) ↔ 0≤l ∧ l<r ∧ 1≤j ∧ j≤r+1 := by
  simp only [diamond,rect,auxC,Crown.flip];split <;> split <;> omega

theorem onY : Y r (markC r c k i) ↔ 0≤k ∧ k≤r ∧ 2≤i ∧ i<r := by
  simp only [Y,rect,markC,Crown.flip];split <;> split <;> omega

theorem onX : X r (auxC r c l j) ↔ 0≤l ∧ l<r ∧ 2≤j ∧ j≤r := by
  simp only [X,rect,auxC,Crown.flip];split <;> split <;> omega

theorem blocksDisjoint (z : 3≤r) (x : k=0 ∨ k=1) (y : i=0 ∨ i=1)
    (eq : markC r c k 1=markC r d i 1) : c=d := by
  obtain ⟨s,t⟩ := c
  obtain ⟨u,v⟩ := d
  cases s <;> cases t <;> cases u <;> cases v <;> simp [markC,Crown.flip] at eq ⊢ <;> omega

namespace Board
variable (B : Board r 2 a)

theorem angles (e : B.chosen (markC r c k 1) (auxC r c l j)) (h : 0≤k) (b : k≤r) :
    0≤l ∧ l<r ∧ l≤k ∧ k≤l+1 ∧ (j=1 ∨ j=2 ∨ (j=2*r+2 ∧
      (k+Crown.flip r c.1 0 + (if c.2 then r else 0))%2=a)) := by
  have := B.hr
  have g := B.ha
  have t := B.travel e (onInk.mpr (by omega))
  obtain ⟨f,v⟩ := c
  cases f <;> cases v <;> simp only [markC,Crown.flip,auxC,Bool.false_eq_true,↓reduceIte] at t ⊢ <;> omega

theorem contact (g : live r a c) : B.chosen (markC r c 0 0) (auxC r c 0 1) := by
  have := B.hr
  have := B.ha
  obtain ⟨x,y⟩ := c
  let k := Crown.flip r x 0
  have h : k=0 ∨ k=r := by unfold k Crown.flip;split <;> omega
  have L : Crown.flip (r-1) x 0=level r k := by unfold level k Crown.flip;split <;> omega
  cases y
  · have t := B.pinL h (by simpa [live,k] using g)
    rw [← L] at t
    exact t
  have t := B.pinR h (by simp only [live,↓reduceIte] at g;unfold k;omega)
  rw [← L,show r+2-1=r+1 by omega] at t
  simpa only [k,markC,auxC,Crown.flip,↓reduceIte,Int.sub_zero,show r+2-1=r+1 by omega] using t

end Board
end Thin.Loss
