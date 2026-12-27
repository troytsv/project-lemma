import MiddlePassCell
namespace MiddlePass.Table
open Interval Band
noncomputable section
variable {a c x y i j t : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Name Token
variable {n m : Name}

open Classical
variable {b : Bool}

theorem law (s : Rim.Size a c) (g : Base a c) (t : Common a c) :
    Crown a c where
  lastY _ f := xAfterY s t f
  pen P Q f := by
    have := s.width;have := s.offset
    have j : 3*a-3≤3*a-3 := Nat.le_refl _
    have k : 3*a-3≤3*a := by omega
    have d : 3*a-3≠move a P := by cases P <;>simp [move] <;>omega
    have p : marks a c (cut a c Q (3*a-3))=flags (if P then n28 else n22) := by
      rw [stamping s f j k]
      cases P <;> simp [flags,show 3*a-3≠3*a-2 by omega,show 3*a-3≠3*a-1 by omega,
        show 3*a-3≠3*a by omega]
    have e : move a P=max (3*a-3) (move a P) := by cases P <;>simp [move] <;>omega
    unfold z
    rw [value s f j k d p g]
    have w : ∀ b : Bool, ∀ v, rule (if b then n28 else n22) v=(v.l && !v.h) :=
      by intro b v;cases b <;>rfl
    rw [w,Bool.and_eq_true,boolNot,lbool s f j k e,hbool s j k]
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
  last P f := by
    have := s.width;have := s.offset
    have l : 3*a-3≤3*a-1 := by omega
    have k : 3*a-1≤3*a := by omega
    have d : 3*a-1≠move a false := by simp [move];omega
    have e : move a false=max (3*a-1) (move a false) := by simp [move]
    have p : marks a c (cut a c P (3*a-1))=flags
        (if P (4*a-2) then if P (4*a-3) then n115 else n83
         else if P (4*a-3) then n51 else n19) := by
      rw [stamping s f l k]
      have t : point a 1=4*a-2 := by unfold point;split <;>omega
      have t' : point a 0=4*a-3 := rfl
      by_cases v : P (4*a-3) <;> by_cases w : P (4*a-2) <;>
        simp [flags,read,t,t',w,v,show 3*a-1≠3*a-3 by omega,show 3*a-1≠3*a-2 by omega]
    unfold lastC
    rw [value s f l k d p g]
    by_cases v : P (4*a-3) <;> by_cases w : P (4*a-2) <;>
      simp only [w,v,ite_true,ite_false,rule,Bool.and_eq_true,boolNot,eqB,lbool s f l k e,
       hbool s l k,ubool s (by omega : 3*a-2≤3*a-1) k,vbool s (Nat.le_refl _) k,and_assoc]


end
end MiddlePass.Table
#print axioms MiddlePass.Table.law
