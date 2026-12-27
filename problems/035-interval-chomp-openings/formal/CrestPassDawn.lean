import CrestPassShelf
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


def sink (b : Bool) : List (Nat × Nat) :=
  if b then [(197,0),(199,1),(774,1)]
  else [(193,1),(194,0),(197,0),(198,1),(773,0),(774,1)]

def restricted (b : Bool) : List Joint :=
  if b then [solid,behindH] else [behindH,⟨false,true,false,true⟩]

variable {s t n : Nat} {b' : Bool} {p q r' : Joint}

theorem step (h : (s,(x+gap q+gap p)%2) ∈ sink b')
    (l : p ∈ restricted b') (u : q ∈ restricted b') :
    (stride p q s,x%2) ∈ sink b' := by
  have d : ((sink b').all fun y => (restricted b').all fun p => (restricted b').all fun q =>
    decide ((stride p q y.1,(y.2+gap p+gap q)%2) ∈ sink b')) = true := by
    cases b' <;> decide +kernel
  have g:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp d _ h) _ l) _ u
  rw [show ((x+gap q+gap p)%2+gap p+gap q)%2=x%2 by omega] at g
  exact of_decide_eq_true g

theorem finish (h : (s,(1+gap r'+gap q+gap p)%2) ∈ sink b')
    (l : p ∈ restricted b') (u : q ∈ restricted b') (z : r' ∈ restricted b') :
    doneAt p q r' right s = 1 := by
  have d : ((sink b').all fun y => (restricted b').all fun p => (restricted b').all fun q =>
    (restricted b').all fun w => if (1+gap w+gap q+gap p)%2=y.2 then
      doneAt p q w right y.1 == 1 else true) = true := by cases b' <;> decide +kernel
  have g:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp d _ h) _ l) _ u) _ z
  rw [ite_eq_left rfl] at g
  exact beq_iff_eq.mp g

def rem (a k : Nat) (P : Board) (i : Nat) := 1 + Trio.left a k P i

theorem add (a k : Nat) (P : Board) (l : 1≤i) :
    rem a k P (i+1+1) = rem a k P i + gap (joint a k P (i+1)) +
      gap (joint a k P (i+2)) := by
  unfold rem;rw [Trio.next _ _ _ (by omega),Trio.next _ _ _ l,
    show i+1+1=i+2 by omega];omega

theorem read (n : Nat) (g : ∀ j, 1≤j → j≤3+2*n → joint a k P j ∈ restricted b')
    (v : (s,rem a k P (3+2*n)%2) ∈ sink b') :
    CrestRead.inside (joint a k P) right n s = 1 := by
  induction n generalizing s with
  | zero =>
    rw [CrestRead.inside]
    have eq : rem a k P 3 = 1+gap (joint a k P 1)+gap (joint a k P 2)+gap (joint a k P 3) := by
      rw [rem,Trio.base];omega
    change (s,rem a k P 3%2) ∈ sink b' at v
    rw [eq] at v
    exact finish v (g _ (by omega) (by omega)) (g _ (by omega) (by omega)) (g _ (by omega) (by omega))
  | succ n ih =>
    rw [CrestRead.inside]
    rw [show 3+2*(n+1)=3+2*n+1+1 by omega,add _ _ _ (by omega)] at v
    exact ih (fun j l u=>g j l (by omega)) (step v (g _ (by omega) (by omega)) (g _ (by omega) (by omega)))

theorem darkStep (h : (s,(x+gap q+gap p)%2) ∈ orbit true)
    (l : p ∈ glyphs) (u : q ∈ restricted false) (z : p.q=true) :
    (stride p q s,x%2) ∈ sink false := by
  have d : ((orbit true).all fun y => glyphs.all fun p => (restricted false).all fun q =>
    if p.q then decide ((stride p q y.1,(y.2+gap p+gap q)%2) ∈ sink false) else true) = true :=
    by decide +kernel
  have g:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp d _ h) _ l) _ u
  rw [ite_eq_left z,show ((x+gap q+gap p)%2+gap p+gap q)%2=x%2 by omega] at g
  exact of_decide_eq_true g

theorem darkEnd (h : (s,(1+gap r'+gap q+gap p)%2) ∈ orbit true)
    (l : p ∈ glyphs) (u : q ∈ restricted false) (v : r' ∈ restricted false)
    (z : p.q=true) : doneAt p q r' right s = 1 := by
  have d : ((orbit true).all fun y => glyphs.all fun p => (restricted false).all fun q =>
    (restricted false).all fun w => if p.q=true ∧ (1+gap w+gap q+gap p)%2=y.2 then
      doneAt p q w right y.1 == 1 else true) = true := by decide +kernel
  have g:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp d _ h) _ l) _ u) _ v
  rw [ite_eq_left ⟨z,rfl⟩] at g
  exact beq_iff_eq.mp g

#print axioms read
#print axioms darkStep
#print axioms darkEnd
end Dawn

end
end Screen.DuoPass.FifthHigh
