import GapPassPair
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

namespace Rail

def tags (b d : Bool) : List (Nat × Bool × Bool) :=
  match b,d with
  | true,false => [(176,false,false),(177,true,false),(179,false,false)]
  | true,true => [(176,false,true),(176,true,false),(177,false,false),(177,true,true),
      (178,false,false),(179,false,true),(179,true,false),(692,false,false),(730,true,false),(731,false,false)]
  | false,false => [(197,false,false),(216,true,false)]
  | false,true => [(193,false,false),(195,true,false),(196,false,false),(197,false,true),(197,true,false),
      (198,false,false),(199,false,false),(200,true,false),(216,true,true),(774,false,false)]

def pulse (i j x : Nat) := if x=i ∨ x=j then behindH else solid
def left (i j : Nat) := decide (0<i ∧ i≤j)
def nick (j : Nat) := decide (0<j)
def enter (b : Bool) (u v : Joint) := openAt (if b then Profile.pair else behindH) u v 7
def works (d : Bool) (f : Joint → Joint → Nat) (b i j : Bool) : Bool :=
  decide ((f solid solid,i,j) ∈ tags b d) &&
  (!i || decide ((f solid behindH,false,j) ∈ tags b d)) &&
  (!j || (decide ((f behindH solid,i,false) ∈ tags b d) && decide ((f solid behindH,i,false) ∈ tags b d))) &&
  (!(i && j) || decide ((f behindH behindH,false,false) ∈ tags b d))

theorem head (b d : Bool) : works d (enter b) b true d=true := by cases b <;> cases d <;> decide +kernel
theorem more (b d : Bool) : ((tags b d).all fun p=>works d (fun u v=>stride u v p.1) b p.2.1 p.2.2)=true :=
  by cases b <;> cases d <;> decide +kernel
theorem endOK (b d : Bool) : ((tags b d).all fun p=>p.2.1 ||
    (doneAt (if p.2.2 then behindH else solid) (if d then behindH else solid) behindH
      ⟨true,true,b⟩ p.1 == 1))=true := by cases b <;> cases d <;> decide +kernel

variable {b : Bool} {f : Joint → Joint → Nat}
theorem advance (o : x%2=1) (l : 2≤x) (h : i%2=0) (ne : i≠j)
    (w : works (nick j) f b (left i (x+2)) (left j (x+2))=true) :
    (f (pulse i j (x+2)) (pulse i j (x+1)),left i x,left j x) ∈ tags b (nick j) := by
  simp only [works,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at w
  have ⟨⟨⟨a,c⟩,d⟩,e⟩:=w
  have hi : x+2≠i:=by omega
  by_cases v:i=x+1
  · have l₁ : left i (x+2)=true := by unfold left;rw [decide_eq_true_eq];omega
    have l₂ : left i x=false:=by unfold left;rw [decide_eq_false_iff_not];omega
    by_cases u:j=x+2
    · have l₃ : left j (x+2)=true := by unfold left;rw [decide_eq_true_eq];omega
      have l₄ : left j x=false:=by unfold left;rw [decide_eq_false_iff_not];omega
      simp only [l₁,l₃,Bool.true_and,Bool.true_eq_false,false_or] at e
      rw [l₂,l₄,pulse,pulse,ite_eq_left (.inr u.symm),ite_eq_left (.inl v.symm)]
      exact e
    have l₃ : left j (x+2)=left j x:=by unfold left;apply decide_eq_decide.mpr;omega
    simp only [l₁,l₃,Bool.true_eq_false,false_or] at c
    rw [l₂,pulse,pulse,ite_eq_right (by omega),ite_eq_left (.inl v.symm)]
    exact c
  have l₁ : left i (x+2)=left i x:=by unfold left;apply decide_eq_decide.mpr;omega
  by_cases u:j=x+2 ∨ j=x+1
  · have l₃ : left j (x+2)=true := by unfold left;rw [decide_eq_true_eq];omega
    have l₄ : left j x=false:=by unfold left;rw [decide_eq_false_iff_not];omega
    simp only [l₁,l₃,Bool.true_eq_false,false_or] at d
    rw [l₄,pulse,pulse]
    rcases u with u|u
    · rw [ite_eq_left (by omega),ite_eq_right (by omega)];exact d.1
    rw [ite_eq_right (by omega),ite_eq_left (by omega)];exact d.2
  have l₃ : left j (x+2)=left j x:=by unfold left;apply decide_eq_decide.mpr;omega
  rw [l₁,l₃] at a
  rw [pulse,pulse,ite_eq_right (by omega),ite_eq_right (by omega)]
  exact a
theorem cycle (m : Nat) (l : 4≤i) (v : i%2=0) (d : j=0 ∨ 3≤j) (ne : i≠j)
    (z : ∀ x, 3≤x → x≤3+2*m → joint a k P x=pulse i j x)
    (u : joint a k P 2=if nick j then behindH else solid) (w : joint a k P 1=behindH)
    (s : (t,left i (3+2*m),left j (3+2*m)) ∈ tags b (nick j)) :
    inside (joint a k P) ⟨true,true,b⟩ m t=1 := by
  induction m generalizing t with
  | zero =>
    have h:=List.all_eq_true.mp (endOK b (nick j)) _ s
    have f : left i (3+2*0)=false:=by unfold left;rw [decide_eq_false_iff_not];omega
    have g : pulse i j 3 = if left j (3+2*0) then behindH else solid:=by
      unfold pulse left;split <;> split <;> simp_all only [decide_eq_true_eq] <;> omega
    rw [inside,u,w,z _ (by omega) (by omega),g]
    simp only [f,Bool.false_or,beq_iff_eq] at h
    exact h
  | succ m ih =>
    rw [inside,z _ (by omega) (by omega),z _ (by omega) (by omega)]
    apply ih (fun x l u=>z x l (by omega))
    apply advance (f:=fun u v=>stride u v t) (x:=3+2*m) (by omega) (by omega) v ne
    rw [show 3+2*(m+1)=3+2*m+2 by omega] at s
    have h:=List.all_eq_true.mp (more b (nick j)) _ s
    dsimp only at h
    exact h
#print axioms cycle
end Rail
end
end Screen.Coast.GapPass
