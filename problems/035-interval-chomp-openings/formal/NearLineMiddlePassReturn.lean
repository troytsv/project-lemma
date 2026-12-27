import NearLineMiddlePassCell
namespace NearPass.Table
open Interval Band
noncomputable section
variable {a c x y i j t : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Name Token
variable {n m : Name}

open Classical
variable {b : Bool}

structure Tips (a c : Nat) : Prop where
  pen : ∀ y P, After a c y P → ¬goodAt a c off P (z a)
  last : ∀ P, After a c false P → ¬goodAt a c off P (lastC a)

theorem law (s : NearRim.Size a c) (g : Base a c) (t : Common a c) (k : Tips a c) :
    Crown a c where
  lastY _ f := xAfterY s t f
  pen := k.pen
  last := k.last
  other y P f := by
    have := s.width;have := s.offset
    have j : 3*a-2≤move a (!y) := by cases y <;>simp [move] <;>omega
    have k : move a (!y)≤3*a := by cases y <;>simp [move] <;>omega
    have l : 3*a-3≤move a (!y) := by omega
    have d : move a (!y)≠move a y := by cases y <;>simp [move] <;>omega
    have e : move a false=max (move a (!y)) (move a y) := by cases y <;>simp [move] <;>omega
    have p : marks a c (cut a c P (move a (!y)))=flags (if P (4*a-3) then n53 else n21) := by
      rw [stamping s f l k]
      have b : read a P 0=decide (P (4*a-3)) := rfl
      have u : y=true → read a P 1=false := by intro v;subst y;have t:=f.clip; simp [read,point]; intro p;have := t _ p;simp [move,D] at this;omega
      rw [b]
      cases y <;> by_cases w : P (4*a-3) <;> simp [w,flags,move,show 3*a-2≠3*a-3 by omega,
        show 3*a-2≠3*a-1 by omega,show 3*a≠3*a-3 by omega,show 3*a≠3*a-1 by omega,u]
    rw [value s f l k d p g]
    by_cases q : P (4*a-3) <;> simp only [q,ite_true,ite_false,rule,Bool.and_eq_true,boolNot,
      lbool s f l k e,hbool s l k,ubool s j k,and_assoc]

end
end NearPass.Table
#print axioms NearPass.Table.law
