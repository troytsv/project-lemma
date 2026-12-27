import CrestPassDawnLoss
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Dawn


variable {s : Nat} {p q : Joint} {d : Bool}

def states (d : Bool) : List (Nat × Nat) :=
  if d then [(200,0)] else [(193,1),(194,0),(195,0),(196,1)]
def picks (d : Bool) : List Joint :=
  if d then [⟨false,true,false,true⟩,⟨true,true,false,true⟩] else restricted true

theorem lineStep (h : (s,(x+gap q+gap p)%2) ∈ states d)
    (l : p ∈ picks d) (u : q ∈ restricted true) :
    (stride p q s,x%2) ∈ states false ∧
    (q.q=true → stride p q s=195 ∨ stride p q s=196) := by
  have b : ((states d).all fun y => (picks d).all fun p => (restricted true).all fun q =>
    decide ((stride p q y.1,(y.2+gap p+gap q)%2) ∈ states false ∧
      (q.q=true → stride p q y.1=195 ∨ stride p q y.1=196))) = true := by
    cases d <;> decide +kernel
  have g:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp b _ h) _ l) _ u
  rw [show ((x+gap q+gap p)%2+gap p+gap q)%2=x%2 by omega] at g
  exact of_decide_eq_true g

theorem lineEnd (h : (s,(1+gap behindH+gap solid+gap p)%2) ∈ states d)
    (l : p ∈ picks d) : doneAt p solid behindH right s = 0 := by
  have b : ((states d).all fun y => (picks d).all fun p =>
    if (1+gap behindH+gap solid+gap p)%2=y.2 then doneAt p solid behindH right y.1 == 0
    else true) = true := by cases d <;> decide +kernel
  have g:=List.all_eq_true.mp (List.all_eq_true.mp b _ h) _ l
  rw [ite_eq_left rfl] at g
  exact beq_iff_eq.mp g

theorem voidRead (n : Nat) (h : s=195 ∨ s=196 ∨ s=197)
    (g : ∀ j, 1≤j → j≤3+2*n → joint a k P j=behindH) :
    CrestRead.inside (joint a k P) right n s = if s=197 then 1 else 0 := by
  induction n with
  | zero =>
    rw [CrestRead.inside,g _ (by omega) (by omega),g _ (by omega) (by omega),g _ (by omega) (by omega)]
    rcases h with rfl|rfl|rfl <;> decide +kernel
  | succ n ih =>
    rw [CrestRead.inside,g _ (by omega) (by omega),g _ (by omega) (by omega),
      show stride behindH behindH s=s by rcases h with rfl|rfl|rfl <;> decide +kernel]
    exact ih (fun j l u=>g j l (by omega))

theorem behind (g : p ∈ restricted true) (z : p.q=false) : p=behindH := by
  simp [restricted] at g;rcases g with rfl|rfl <;> first | rfl | contradiction

theorem lineRead (n : Nat) (l : 2≤i) (u : i<3+2*n) (e : i%2=0)
    (z : (joint a k P i).q=true)
    (w : ∀ j, 1≤j → j<i → (joint a k P j).q=false)
    (f : ∀ j, 1≤j → j<3+2*n → joint a k P j ∈ restricted true)
    (r : joint a k P (3+2*n) ∈ picks d)
    (h : (s,rem a k P (3+2*n)%2) ∈ states d) :
    CrestRead.inside (joint a k P) right n s = 0 := by
  induction n generalizing s d with
  | zero =>
    change (s,rem a k P 3%2) ∈ states d at h
    rw [show i=2 by omega] at z
    have q : joint a k P 2=solid := by
      have t:=f 2 (by omega) (by omega)
      simp [restricted] at t;rcases t with t|t
      · exact t
      rw [t] at z;contradiction
    have p:=behind (f 1 (by omega) (by omega)) (w 1 (by omega) (by omega))
    have eq : rem a k P 3 = 1+gap (joint a k P 1)+gap (joint a k P 2)+gap (joint a k P 3) := by
      rw [rem,Trio.base];omega
    rw [eq,q,p] at h
    rw [CrestRead.inside,q,p]
    exact lineEnd h r
  | succ n ih =>
    rw [CrestRead.inside]
    rw [show 3+2*(n+1)=3+2*n+1+1 by omega,add _ _ _ (by omega)] at h
    have t:=lineStep h r (f _ (by omega) (by omega))
    by_cases b : i=3+2*n+1
    · rw [b] at z
      have c:=t.2 z
      rw [voidRead n (by omega) (fun j l u=>behind (f _ l (by omega)) (w _ l (by omega))),
        ite_eq_right (by omega)]
    exact ih (by omega) (fun j l u=>f _ l (by omega)) (f _ (by omega) (by omega)) t.1

#print axioms lineRead
end Dawn

end
end Screen.DuoPass.FifthHigh
