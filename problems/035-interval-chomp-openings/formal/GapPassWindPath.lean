import GapPassWindBank
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

open DuoPass.FifthHigh
namespace Wind
variable {h v b d : Nat}


variable {F:Nat→Joint} {L L':Stage} {p q:Joint}

def tipFor (l:Stage) : Tip:=if dark l then noQ else right
inductive Trace (F:Nat→Joint) : Stage→Nat→Prop
 | stop {l} (h:∀ s,(l,s)∈bank → s≠0 → doneAt (F 3) (F 2) (F 1) (tipFor l) s=1) : Trace F l 3
 | step {l l' z} (e:(F (z+2),F (z+1),l')∈arrows l) (d:Trace F l' z) : Trace F l (z+2)

theorem follow (trace:Trace F L x) (m:Nat) (e:3+2*m=x) (h:(L,y)∈bank) (d:y≠0) :
    inside F (tipFor L) m y=1 := by
  induction trace generalizing m y with
  | stop f => have : m=0:=by omega
              subst m;exact f y h d
  | @step l l' z a p0 ih =>
    cases m with
    | zero=> have : z=1:=by omega
             subst z;cases p0
    | succ m =>
      obtain ⟨b,t,p⟩:=jump a h
      rw [seed,ite_eq_right d] at b p
      have eq:tipFor l'=tipFor l:=by unfold tipFor;rw [t]
      rw [inside,show 3+2*m=z by omega,←eq]
      exact ih m (by omega) b p

theorem beginWalk (trace:Trace F L (3+2*m+2)) (l:(L,0)∈starts)
    (top:F (3+2*m+3)=if dark L then lastN else thin) :
    inside F (tipFor L) m (header m F (if dark L then 6 else 7))=1 := by
  generalize e:3+2*m+2=x at trace
  cases trace with
  | stop h=>omega
  | @step _ l' z a t =>
    have w:(L,0)∈bank:=of_decide_eq_true (List.all_eq_true.mp initial _ l)
    obtain ⟨b,g,p⟩:=jump a w
    have u:=follow t m (by omega) b p
    rw [show z=3+2*m by omega] at u
    unfold tipFor at u ⊢
    rw [g] at u
    rw [header,top]
    cases o:dark L <;> simp [seed,o,thin] at u ⊢ <;> exact u

#print axioms beginWalk
end Wind
end
end Screen.Coast.GapPass
