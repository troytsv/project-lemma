import FanFifthBAll
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
open Middle
namespace Ends

namespace Window
variable {n t : Nat}
def route (k m i : Nat) := if i=4 then m+1 else k+6
def seed (i : Nat) := if i=4 then 216 else 200

theorem rail (l : i=4 ∨ i=5) (J:Nat → Joint)
    (q1 : J 1=Spin.piece false true) (q2 : J 2=solid) (q3 : J 3=solid)
    (q4 : J 4=Spin.piece (decide (i≠4)) true)
    (q5 : J 5=Spin.piece (decide (i≠5)) true)
    (q6 : J 6=Spin.piece true (decide (i≠5)))
    (up : ∀ j,7≤j → j≤7+2*n → J j=solid) :
    CrestRead.inside J ⟨true,true,false⟩ (n+2) (seed i)=1 := by
  induction n with
  | zero =>
    rw [CrestRead.inside,CrestRead.inside,CrestRead.inside,up 7 (by omega) (by omega),
      q6,q5,q4,q3,q2,q1]
    rcases l with rfl|rfl <;> decide +kernel
  | succ n ih =>
    have still : stride solid solid (seed i)=seed i := by rcases l with rfl|rfl <;> decide +kernel
    rw [CrestRead.inside,up _ (by omega) (by omega),up _ (by omega) (by omega),still]
    exact ih fun j l u=>up j l (by omega)

theorem ash (s : Bounds a c k m) (l:i=4 ∨ i=5)
    (f : Room a c (3*a) P)
    (q : ∀ j,j<a → (P (3*a+j) ↔ j≠i ∧ j≠1 ∧ j≠route k m i))
    (cap : ∀ z,P z → z<4*a) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have q0 : P (3*a) := (q 0 (by omega)).mpr (by unfold route;split <;> omega)
  have v (j) (l:m<j) (u:j≤k) : CrestPass.hole a P j ↔ j=route k m i := by
    unfold CrestPass.hole;rw [q _ (by omega)];omega
  have e : pop (CrestPass.hole a P) (m+1) (k+1)=if i=4 then 1 else 0 := by
    split
    · exact popSingle (x:=m+1) (by omega) (by omega) ((v _ (by omega) (by omega)).mpr
        (by unfold route;split <;> omega))
        (by intro j l u h;rw [v _ l (by omega)] at h;unfold route at h;split at h <;> omega)
    exact pop0 (by intro j l u h;rw [v _ l (by omega)] at h;unfold route at h;split at h <;> omega)
  apply readBoard s.toSize s.e (by omega) f q0 (fun z p=>Nat.le_of_lt (cap _ p)) (by rw [e];split <;> omega)
  intro n r d p _
  rw [e] at p
  have first : openAt solid solid solid r=seed i := by
    rcases l with rfl|rfl <;> simp [CrestPass.rim] at p
    · rcases p with rfl|rfl <;> decide +kernel
    subst r;decide +kernel
  have mk (j) (l:1≤j) (u:j≤m) (b d : Bool) (p:P (3*a+j) ↔ b=true)
      (v:P (3*a+(k+j)) ↔ d=true) : joint a k P j=Spin.piece b d := by
    simp only [joint,Spin.piece,Joint.mk.injEq,Nat.add_assoc (3*a) k]
    exact ⟨Bool.eq_iff_iff.mpr (onB.trans p),onB.mpr (f.haveAt _ (by omega) (by omega)),
      Bool.eq_iff_iff.mpr (onB.trans v),onB.mpr (f.haveAt _ (by omega) (by omega))⟩
  have up (j) (l':7≤j) (u:j≤m) : joint a k P j=solid := by
    change joint a k P j=Spin.piece true true
    apply mk _ (by omega) u <;> rw [q _ (by omega)] <;> unfold route <;> split <;>
      exact ⟨fun _=>rfl,fun _=>by omega⟩
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2≤n)
  rw [show 2+n=n+2 by omega] at d ⊢
  rw [header,up _ (by omega) (by omega),up _ (by omega) (by omega),up _ (by omega) (by omega),
    first,offB.mpr (show ¬P (4*a) from fun p=>by have :=cap _ p;omega)]
  refine rail l _ ?_ ?_ ?_ ?_ ?_ ?_ (fun j l u=>up _ l (by omega))
  all_goals
    try change joint _ _ _ _ = Spin.piece true true
    apply mk _ (by omega) (by omega) <;> rw [q _ (by omega)] <;>
      simp [route] <;> first | omega | split <;> omega
end Window
end Ends
end
end Screen.DuoPass.FanFifth
