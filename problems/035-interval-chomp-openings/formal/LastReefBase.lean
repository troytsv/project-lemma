import LastCutSpec
import LastFrontP
import HFlags
namespace EvenG.LastFront.Reef
open Interval Layers EvenH
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

abbrev play (a m : Nat) := wake a (2*m) m
abbrev countR (m : Nat) (P:Board) := pop P (2*m-2) (2*m+2)
abbrev countB (a m : Nat) (P:Board) := pop P a (6*m+1)
abbrev countT (m : Nat) (P:Board) := pop P (9*m-2) (10*m+1)

structure Rest (a c m : Nat) (P:Board) : Prop where
  f : Current a c (2*m) m P
  head : ∀ i, i<m-2 → P i
  pin : P (a-1)
  cap : ∀ z,P z → z<6*m+1 ∨ 9*m-2≤z ∧ z<10*m+1

structure First (a m j:Nat) (P:Board) : Prop where
  lo : j<m-3
  pt : P (a+j)
  none : ∀ i,i<j → ¬P (a+i)

def safe (j:Nat) := j=0 ∨ j%2=1

theorem noWindow (e:Edge a c m) (s:∀ z,P z → z<6*m+1 ∨ 9*m-2≤z) (u:i<m-2) :
    pop P (2*a-m+i) (2*a+i)=0 := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  exact pop0 fun z l b h=>by have :=s _ h;omega

variable (e:Edge a c m) (p:Rest a c m P)
include e p

theorem Rest.part (h:P x) :
    x<m-2 ∨ (2*m-2≤x ∧ x<2*m+2) ∨ x=a-1 ∨
    (a≤x ∧ x<6*m+1) ∨ (9*m-2≤x ∧ x<10*m+1) := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  have :=p.cap x h;have :=p.f.1 x h;unfold coast at this;omega

theorem Rest.step (b:2*m-2≤x) (d:x≠a-1) : Rest a c m (cut a c P x) := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  exact ⟨p.f.cutAt (by omega),fun i r=>⟨p.head i r,by unfold D;omega⟩,
    ⟨p.pin,by unfold D;omega⟩,fun z h=>p.cap _ h.1⟩

theorem Rest.upper (b:9*m-2≤x) (h:P x) (y:Nat) (l:a≤y) (u:y≤a+1) : P y := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  have :=p.cap x h
  exact p.f.2.2 x h y (.inr ⟨by omega,.inr (.inr (by omega))⟩) (by unfold D;omega)


theorem Rest.pair (h:First a m j P) :
    goodAt a c (play a m) P (j+1) ↔
      (countR m P+(m-4-j)+(if j=0 then 1 else 0))%2=0 := by
  have :=e.eq;have :=e.cm;have :=e.small;have :=e.odd
  have :=h.lo
  have u:j+1<m-2:=by omega
  rw [play,pMove e p.f p.head p.pin u,noWindow e (fun z v=>(p.cap z v).imp_right And.left) u]
  have k:Wn a P 0 (j+1)=1:=by
    apply popSingle (by omega) (by omega) h.pt
    intro z a₁ a₂ r
    have r':P (a+(z-a)):=by rwa [show a+(z-a)=z by omega]
    have e:¬z-a<j:=fun d=>h.none _ d r'
    omega
  rw [k]
  constructor
  · rintro ⟨_,_,i,t,b,_,v⟩
    have : i=j:=by
      have d:¬i<j:=fun d=>h.none i d b
      omega
    subst i;exact v
  exact fun r=>⟨rfl,rfl,j,by omega,h.pt,h.none,r⟩

#print axioms Rest.pair
end
end EvenG.LastFront.Reef
