import TiltLastMark
import FanFifthFlowEnd
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Croft
open UpperShelf
open Screen.Coast
variable {a c k m n r i j h g l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



/-- Skip a suffix of columns with both upper entries missing. -/
def crownBlock (d : Nat) (p : Joint) := openAt (lost true) (lost true) p d

theorem ignore {p : Joint}
    (s : x=7 ∨ x=16 ∨ x=13)
    (l : p=solid ∨ p=Profile.first ∨ p=Profile.pair ∨ p=lost true) :
    stride (lost true) p (crownBlock x (lost true))=crownBlock x p := by
  rcases s with rfl|rfl|rfl <;>
    rcases l with rfl|rfl|rfl|rfl <;> decide +kernel

theorem clip {F : Nat → Joint} (n b : Nat)
    (s : x=7 ∨ x=16 ∨ x=13) (u : b≤n)
    (f : ∀ i,4+2*b<i → i≤3+2*n+3 → F i=lost true)
    (l : F (4+2*b)=solid ∨ F (4+2*b)=Profile.first ∨ F (4+2*b)=Profile.pair ∨ F (4+2*b)=lost true) :
    CrestRead.inside F Profile.right n (header n F x)=
      CrestRead.inside F Profile.right b (crownBlock x (F (4+2*b))) := by
  induction n with
  | zero =>
    have : b=0 := by omega
    subst b;rw [header,f _ (by omega) (by omega),f _ (by omega) (by omega)];rfl
  | succ n ih =>
    by_cases v : b=n+1
    · subst b;rw [header,f _ (by omega) (by omega),f _ (by omega) (by omega),
        show 3+2*(n+1)+1=4+2*(n+1) by omega];rfl
    have hh : F (3+2*n+1)=solid ∨ F (3+2*n+1)=Profile.first ∨ F (3+2*n+1)=Profile.pair ∨
        F (3+2*n+1)=lost true := by
      by_cases r : b=n
      · rwa [show 3+2*n+1=4+2*b by omega]
      exact .inr (.inr (.inr (f _ (by omega) (by omega))))
    rw [header,f _ (by omega) (by omega),f _ (by omega) (by omega),f _ (by omega) (by omega),
      CrestRead.inside,f (3+2*n+2) (by omega) (by omega)]
    rw [←ih (by omega) (fun _ l d=>f _ l (by omega)),header,
      f (3+2*n+3) (by omega) (by omega),f (3+2*n+2) (by omega) (by omega)]
    exact congrArg (CrestRead.inside F Profile.right n) (ignore s hh)

def pool : List (Nat × Nat × Nat) := [
  (124,1,0),(140,0,0),(429,1,0),(430,0,0),(431,0,0),(432,1,0),(448,1,0),
  (450,0,0),(888,1,0),(933,0,0),(124,0,1),(430,1,1),(432,0,1),(449,1,1),
  (453,0,1),(454,0,1),(932,0,1)]

theorem poolStep {p q : Joint} (v : p ∈ glyphs) (w : q ∈ glyphs)
    (h : (x,(y+space q.q+space p.q)%2,z+space q.h+space p.h) ∈ pool) :
    (stride p q x,y%2,z) ∈ pool := by
  have ok : (pool.all fun s=>glyphs.all fun p=>glyphs.all fun q=>
      if space q.h+space p.h≤s.2.2 then
        decide ((stride p q s.1,(s.2.1+space q.q+space p.q)%2,s.2.2-(space q.h+space p.h)) ∈ pool)
      else true)=true := by decide +kernel
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ h) _ v) _ w
  dsimp only at t
  rw [ite_eq_left (by omega),show ((y+space q.q+space p.q)%2+space q.q+space p.q)%2=y%2 by omega,
    show z+space q.h+space p.h-(space q.h+space p.h)=z by omega] at t
  exact of_decide_eq_true t

theorem poolEnd {p q : Joint} (v : p ∈ [solid,behindH]) (w : q ∈ [solid,behindH])
    (h : (x,(1+space q.q+space p.q)%2,0) ∈ pool) :
    doneAt p q behindH Profile.right x=1 := by
  have ok : (pool.all fun s=>[solid,behindH].all fun p=>[solid,behindH].all fun q=>
      if 0=s.2.2 ∧ (1+space q.q+space p.q)%2=s.2.1 then
        doneAt p q behindH Profile.right s.1 == 1 else true)=true := by decide +kernel
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ h) _ v) _ w
  simpa only [and_self,↓reduceIte,beq_iff_eq] using t

theorem poolRead (n : Nat)
    (h : (x,lo a P (3+2*n)%2,hi a k P (3+2*n)) ∈ pool)
    (g : ∀ i,1≤i → i≤3+2*n → joint a k P i ∈ glyphs)
    (one : joint a k P 1=behindH)
    (early : ∀ i,2≤i → i≤3 → joint a k P i∈[solid,behindH])
    (none : hi a k P 3=0) :
    CrestRead.inside (joint a k P) Profile.right n x=1 := by
  induction n generalizing x with
  | zero =>
    rw [CrestRead.inside,one];refine poolEnd (early _ (by omega) (by omega)) (early _ (by omega) (by omega)) ?_
    change (x,lo a P 3%2,hi a k P 3)∈pool at h
    rw [none,show 3=0+1+1+1 by rfl,loGrow a k,loGrow a k,loGrow a k,
      show lo a P 0=0 from pop0 (by intro z l t;omega),one,Nat.zero_add] at h
    exact h
  | succ n ih =>
    rw [CrestRead.inside]
    rw [show 3+2*(n+1)=3+2*n+1+1 by omega,loGrow a k,loGrow a k,hiGrow,hiGrow] at h
    exact ih (poolStep (g _ (by omega) (by omega)) (g _ (by omega) (by omega)) h)
      (fun _ l r=>g _ l (by omega))
#print axioms poolRead

end Croft
end
end Screen.DuoPass.FifthHigh

