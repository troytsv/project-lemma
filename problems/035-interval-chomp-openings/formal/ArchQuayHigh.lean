import ArchQuayStates
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Quay
open Profile CapeRead Relay
set_option maxHeartbeats 1500000
variable {d : Bool}
def tailOdd (a k : Nat) (P : Pos) (i : Nat) := odd (pop P (3*a+k+i) (4*a))
def hiAt (a k : Nat) (P : Pos) (i : Nat) := ink P (3*a+k+i)

structure HighRow (a c k n : Nat) (P : Pos) (d : Bool) : Prop extends Ready a c P where
  cap : ∀ y, P y → y<4*a
  Drow : ∀ y, 2*a≤y → y<3*a → (P y ↔ y≠2*a+2)
  Qrow : ∀ y, 3*a≤y → y<3*a+k+3 → (P y ↔ y<3*a+2 ∧ d=true)
  parity : pop P (3*a+k+3) (4*a)%2=0

theorem toggleH (s : Size a c k n) (l : i≤n) :
    tailOdd a k P i=(tailOdd a k P (i+1) ^^ hiAt a k P i) := by
  have :=s.offset;have :=s.sum
  unfold tailOdd hiAt
  rw [popFront P (by omega : 3*a+k+i<4*a),←inkNat,bitParity,Nat.add_assoc]

theorem jointH (s : Size a c k n) (h : HighRow a c k n P d)
    (l : 3≤i) (r : i≤n) : joint a k P i=pl (hiAt a k P i) := by
  have :=s.offset;have :=s.sum;have :=s.wide
  have q:=offB.mpr (show ¬P (3*a+i) by
    intro p;have :=(h.Qrow _ (by omega) (by omega)).mp p;omega)
  have y:=onB.mpr ((h.Drow (2*a+i) (by omega) (by omega)).mpr (by omega))
  have v:=onB.mpr ((h.Drow (2*a+k+i) (by omega) (by omega)).mpr (by omega))
  simp only [joint,pl,hiAt,y,q,v]

theorem baseH (s : Size a c k n) (h : HighRow a c k n P d) :
    tip a P=h0 d ∧ joint a k P 1=h1 d ∧ joint a k P 2=dropD := by
  have :=s.offset;have :=s.sum;have :=s.big;have :=s.wide
  have z:=offB.mpr (show ¬P (4*a) from fun p=>Nat.lt_irrefl _ (h.cap _ p))
  have v (i) (l : i≤1) : ink P (3*a+i)=d := by
    cases w : d
    · rw [offB,h.Qrow _ (by omega) (by omega)];simp [w]
    rw [onB,h.Qrow _ (by omega) (by omega)]; exact ⟨by omega,w⟩
  have v₀ : ink P (3*a)=d :=v 0 (by decide)
  have r (i) (l : 2≤i) (u : i≤k+2) : ink P (3*a+i)=false := by
    rw [offB,h.Qrow _ (by omega) (by omega)]
    intro t;omega
  have z₁ (i) (l : i≤k+2) (u : i≠2) : ink P (2*a+i)=true := by
    rw [onB,h.Drow _ (by omega) (by omega)];omega
  have z₀ : ink P (2*a)=true :=z₁ 0 (by omega) (by omega)
  have e : ink P (2*a+2)=false := by rw [offB,h.Drow _ (by omega) (by omega)];simp
  simp only [tip,joint,h0,h1,dropD,z,z₀,v₀,v 1 (by decide),Nat.add_assoc (3*a) k,
    Nat.add_assoc (2*a) k,r 2 (by omega) (by omega),r (k+1) (by omega) (by omega),
    r (k+2) (by omega) (by omega),z₁ 1 (by omega) (by omega),z₁ (k+1) (by omega) (by omega),
    z₁ (k+2) (by omega) (by omega),e,true_and]

theorem coreH (s : Size a c k n) (h : HighRow a c k n P d)
    (u : 3+2*m≤n) (b : valid t (tailOdd a k P (3+2*m+1))) :
    inside (joint a k P) (tip a P) m t=1 := by
  induction m generalizing t with
  | zero =>
    obtain ⟨v,g,z⟩:= baseH s h
    have m : tailOdd a k P 3 = false := by simp [tailOdd,odd,h.parity]
    rw [toggleH s (by omega : 3≤n)] at m
    change (tailOdd a k P 4 ^^ hiAt a k P 3)=false at m
    have e : hiAt a k P 3=tailOdd a k P 4 := by
      cases w : hiAt a k P 3 <;> cases p : tailOdd a k P 4 <;>simp [w,p] at m ⊢
    rw [inside,jointH s h (by omega) (by omega),v,g,z,e]
    exact endH _ _ _ b
  | succ m ih =>
    rw [inside,jointH s h (i:=3+2*m+2) (by omega) (by omega),
      jointH s h (i:=3+2*m+1) (by omega) (by omega)]
    apply ih (by omega)
    rw [toggleH s (by omega : 3+2*m+1≤n),
      toggleH s (by omega : 3+2*m+2≤n)]
    rw [show 3+2*(m+1)+1=3+2*m+2+1 by omega] at b
    exact stepH _ _ _ _ b
#print axioms coreH
end Quay
end
end Current.Wide.Arch

