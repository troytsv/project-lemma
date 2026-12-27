import FanFifthRiver
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo

theorem northN (s : Bounds a c k m) (f : Room a c (3*a) P) (h0 : P (3*a))
    (h1 : ¬P (3*a+1)) (l : 4≤i) (u : i<m) (q : P (3*a+i))
    (hi : ∀ j, m-2≤j → j≤m → P (3*a+j))
    (o : Bool) (d : pop P (3*a+2) (3*a+(m-3)+1)%2=o.toNat) :
    Answer a c P (2*a+(k+i)) (2*a+(m-o.toNat)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have ob:o.toNat≤1:=by cases o <;> decide
  refine river s f h0 l (by omega) (by omega) (by omega) ?_
  intro n R hn w
  let g:=joint a k R
  have e (j) (p:1≤j) (v:j≤m-2) :
      g j=⟨ink P (3*a+j),true,false,decide (j≠i)⟩ := by
    unfold g;rw [w.here _ p (by omega),decide_eq_true (by omega : j<m-o.toNat),
      decide_eq_true (by omega : j≠m-o.toNat),decide_eq_false (by omega : ¬(m-o.toNat<j ∧ j<i))]
    simp
  have head : header n g 6=banner o (decide (m-1≠i)) (decide (m-2≠i)) := by
    unfold header
    rw [show 3+2*n+3=m by omega,show 3+2*n+2=m-1 by omega,show 3+2*n+1=m-2 by omega,
      e (m-2) (by omega) (by omega),onB.mpr (hi _ (by omega) (by omega))]
    unfold g
    rw [w.here m (by omega) (by omega),w.here (m-1) (by omega) (by omega),
      onB.mpr (hi (m-1) (by omega) (by omega)),decide_eq_true (by omega : m≠i),
      decide_eq_false (by omega : ¬m<m-o.toNat),decide_eq_false (by omega : ¬(m-o.toNat<m ∧ m<i)),
      decide_eq_false (by omega : ¬(m-o.toNat<m-1 ∧ m-1<i))]
    cases o <;> simp [banner,show m≠m-1 by omega,show m-1≠m by omega,show m-1<m by omega]
  change CrestRead.inside g right n (header n g 6)=1
  rw [head]
  apply Clock.read (P:=R) (a:=a) (k:=k) goodN n i _ l
  · intro j p v;change g j ∈ _
    rw [e _ (by omega) (by omega)]
    by_cases h:j=i
    · subst j;rw [onB.mpr q,decide_eq_false (by omega : ¬i≠i)];decide
    rw [decide_eq_true h];cases ink P (3*a+j) <;> decide
  · intro j p v;change space (g j).u=_
    rw [e _ (by omega) (by omega)]
    by_cases h:j=i <;> simp [space,h] <;> decide
  · change (g 2,g 1) ∈ _
    rw [e 2 (by omega) (by omega),e 1 (by omega) (by omega),offB.mpr h1,
      decide_eq_true (by omega : 1≠i),decide_eq_true (by omega : 2≠i)]
    cases ink P (3*a+2) <;> decide
  rw [show 3+2*n=m-3 by omega,w.level,d,
    show (if i≤m-3 then 1 else 0)=(decide (m-1≠i)).toNat*(decide (m-2≠i)).toNat by
      by_cases x:m-1=i <;> by_cases y:m-2=i <;>
        simp [x,y] <;> repeat' first | omega | split]
  exact sprHead _ _ _ (by simp;omega)

#print axioms northN

end
end Screen.DuoPass.FanFifth
