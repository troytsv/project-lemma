import TiltLastDark
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Tilt
open UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



def air : List (Nat × Nat) := [(448,1),(450,0),(933,0)]
def lights : List Joint := [solid,behindH]

theorem airStep {p q : Joint} (g : p∈lights) (h : q∈lights)
    (e : (x,(y+space q.q+space p.q)%2)∈air) : (stride p q x,y%2)∈air := by
  have ok : (air.all fun s=>lights.all fun u=>lights.all fun v=>
      decide ((stride u v s.1,(s.2+space v.q+space u.q)%2)∈air))=true := by decide +kernel
  have t :=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ e) _ g) _ h
  rw [show ((y+space q.q+space p.q)%2+space q.q+space p.q)%2=y%2 by omega] at t
  exact of_decide_eq_true t

theorem airEnd {p q : Joint} (g : p∈lights) (h : q∈lights)
    (e : (x,(1+space q.q+space p.q)%2)∈air) : doneAt p q behindH Profile.right x=1 := by
  have ok : (air.all fun s=>lights.all fun u=>lights.all fun v=>
      if (1+space v.q+space u.q)%2=s.2 then doneAt u v behindH Profile.right s.1==1 else true)=true :=
        by decide +kernel
  have t :=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ e) _ g) _ h
  simpa only [↓reduceIte,beq_iff_eq] using t

theorem airRead (n : Nat) (b : (x,lo a P (3+2*n)%2)∈air)
    (g : ∀ i,1≤i → i≤3+2*n → joint a k P i ∈ lights) (h : joint a k P 1=behindH) :
    CrestRead.inside (joint a k P) Profile.right n x=1 := by
  induction n generalizing x with
  | zero =>
    rw [CrestRead.inside,h];refine airEnd (g _ (by omega) (by omega)) (g _ (by omega) (by omega)) ?_
    rw [show 3+2*0=0+1+1+1 by omega,loGrow a k,loGrow a k,loGrow a k,
      show lo a P 0=0 from pop0 (by intro z d r;omega),h,Nat.zero_add] at b
    exact b
  | succ n ih =>
    rw [CrestRead.inside]
    rw [show 3+2*(n+1)=3+2*n+1+1 by omega,loGrow a k,loGrow a k] at b
    exact ih (airStep (g _ (by omega) (by omega)) (g _ (by omega) (by omega)) b)
      (fun _ l r=>g _ l (by omega))

def state (odd : Bool) (x : Nat) :=
  if odd then x=141 ∨ x=451 else x=125 ∨ x=444

theorem sky (n : Nat) {odd : Bool} (s : state odd x)
    (l : 2≤t) (e : t%2=0) (u : t<3+2*n) (w : odd=true → 2<t)
    (B : lo a P (3+2*n)%2=0)
    (g : ∀ i,1≤i → i<t → joint a k P i∈lights) (one : joint a k P 1=behindH)
    (j : joint a k P t=(if odd then Profile.first else behindH))
    (f : ∀ i,t<i → i≤3+2*n → joint a k P i=solid) :
    CrestRead.inside (joint a k P) Profile.right n x=1 := by
  induction n generalizing x with
  | zero =>
    have h : t=2 := by omega
    have b : odd=false := by cases odd <;> first | rfl | (have :=w rfl;omega)
    subst t;subst odd
    rw [CrestRead.inside,one,j,f _ (by omega) (by omega)]
    rcases (show x=125 ∨ x=444 from s) with h|h <;> subst x <;> decide +kernel
  | succ n ih =>
    rw [CrestRead.inside,f _ (by omega) (by omega)]
    rw [show 3+2*(n+1)=3+2*n+1+1 by omega,loGrow a k,loGrow a k,
      show 3+2*n+1+1=3+2*n+2 by omega,f (3+2*n+2) (by omega) (by omega)] at B
    by_cases h : t=3+2*n+1
    · subst t;rw [j] at B ⊢
      apply airRead n _ (fun _ l r=>g _ l (by omega)) one
      cases odd <;> simp only [state,↓reduceIte,Bool.false_eq_true] at s <;>
        rcases s with hx|hx <;> subst x
      all_goals
        simp [solid,behindH,Profile.first,space] at B
        first | (rw [show lo a P (3+2*n)%2=0 by omega];decide +kernel)
              | (rw [show lo a P (3+2*n)%2=1 by omega];decide +kernel)
    rw [f _ (by omega) (by omega)] at B ⊢
    simp [solid,space] at B
    refine ih ?_ (by omega) B (fun _ l r=>f _ l (by omega))
    cases odd <;> simp only [state,↓reduceIte,Bool.false_eq_true] at s <;>
      rcases s with hx|hx <;> subst x <;> unfold state <;> decide +kernel
#print axioms sky

end Tilt
end
end Screen.DuoPass.FifthHigh

