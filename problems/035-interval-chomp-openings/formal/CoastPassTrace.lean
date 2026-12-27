import CoastPassCorridor
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def trace (a t y : Nat) (P : Board) (z : Nat) :=
 if z<t ∧ z<y then 3 + pop P (3*a+1) (3*a+z+1)%2
 else if z<t then 2 else if z<y then 1 else 0

def col (a t y : Nat) (P : Board) (i : Nat) : Joint :=
 ⟨if i<t then ink P (3*a+i) else false,decide (i≠t),false,decide (i≠y)⟩

theorem tick (p : (y=t+1 ∧ pop P (3*a+1) (3*a+t)%2=1) ∨
      (y+1=t ∧ pop P (3*a+1) (3*a+t)%2=0)) :
    (col a t y P (z+1),trace a t y P z) ∈ edges (trace a t y P (z+1)) := by
  have l : pop P (3*a+1) (3*a+(z+1)+1) =
    pop P (3*a+1) (3*a+z+1) + bit P (3*a+(z+1)) := by
    rw [grow _ (by omega),Nat.add_assoc (3*a) z]
  have d : t=z+1 → pop P (3*a+1) (3*a+t)=pop P (3*a+1) (3*a+z+1) := by
    intro e; rw [e, Nat.add_assoc]
  have e : t=z+2 → pop P (3*a+1) (3*a+t)=pop P (3*a+1) (3*a+(z+1)+1) := by
    intro e; rw [e,Nat.add_assoc (3*a) (z+1) 1]
  have g : (ink P (3*a+(z+1))=true ∧ bit P (3*a+(z+1))=1) ∨
      (ink P (3*a+(z+1))=false ∧ bit P (3*a+(z+1))=0) := by
    by_cases b : P (3*a+(z+1))
    · exact .inl ⟨onB.mpr b,bit1 b⟩
    exact .inr ⟨offB.mpr b,bit0 b⟩
  unfold trace col
  by_cases h : z+1<t ∧ z+1<y
  · have u : z+1≠t := by omega
    have v : z+1≠y := by omega
    rw [ite_eq_left h.1,ite_eq_left (by omega : z<t ∧ z<y),ite_eq_left h,ite_eq_left h.1]
    rcases g with ⟨g,b⟩|⟨g,b⟩ <;>
      rw [g,decide_eq_true u,decide_eq_true v] <;>
      rcases (show pop P (3*a+1) (3*a+z+1)%2=0 ∨ pop P (3*a+1) (3*a+z+1)%2=1 by omega) with q|q <;>
      first | rw [q,show pop P (3*a+1) (3*a+(z+1)+1)%2=0 by omega];decide
            | rw [q,show pop P (3*a+1) (3*a+(z+1)+1)%2=1 by omega];decide

  rw [ite_eq_right h]
  by_cases w : z<t ∧ z<y
  · rw [ite_eq_left w]
    by_cases f : z+1=t
    · rw [ite_eq_right (by omega : ¬z+1<t),decide_eq_false (by omega : ¬z+1≠t),
          decide_eq_true (by omega : z+1≠y),ite_eq_right (by omega : ¬z+1<t),
          ite_eq_left (by omega : z+1<y),show pop P (3*a+1) (3*a+z+1)%2=1 by omega]
      decide
    rw [ite_eq_left (by omega : z+1<t),decide_eq_false (by omega : ¬z+1≠y),
          decide_eq_true (by omega : z+1≠t),ite_eq_left (by omega : z+1<t)]
    rcases g with ⟨g,b⟩|⟨g,b⟩
    · rw [g,show pop P (3*a+1) (3*a+z+1)%2=1 by omega];decide
    rw [g,show pop P (3*a+1) (3*a+z+1)%2=0 by omega];decide
  rw [ite_eq_right w,ite_eq_right (by omega : ¬z+1<t),
      ite_eq_right (by omega : ¬z+1<y),ite_eq_right (by omega : ¬z+1<t)]
  by_cases b : z<t
  · rw [ite_eq_left b,decide_eq_false (by omega : ¬z+1≠t),decide_eq_true (by omega : z+1≠y)]
    decide
  rw [ite_eq_right b,decide_eq_true (by omega : z+1≠t)]
  by_cases c : z<y
  · rw [ite_eq_left c,decide_eq_false (by omega : ¬z+1≠y)];decide
  rw [ite_eq_right c,decide_eq_true (by omega : z+1≠y)];decide

#print axioms tick
end
end Screen.Coast.Narrow
