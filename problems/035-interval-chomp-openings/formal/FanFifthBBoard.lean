import FanFifthBRead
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

variable {t g z : Nat}
def okay (k m t : Nat) : Prop := t=0 ∨ t=m-1 ∨ (m<t ∧ t≤k+3) ∨
  (k+4<t ∧ t≤k+m-2 ∧ (t-k)%2=0)
def face (k m g t i : Nat) : Prop :=
  i≠k+4 ∧ i≠g ∧ (t=0 ∨ i≠m ∧ i≠t)

namespace Spin

theorem head (s : Bounds a c k m) (w : okay k m t)
    (b : Bool) (l : 2≤z) (u : z≤m-2)
    (i : Nat) (r : (i=7 ∧ ¬(m<t ∧ t≤k)) ∨ ((i=15 ∨ i=16) ∧ m<t ∧ t≤k)) :
    track b (flag z (m-3)) (flag (t-k) (m-3))
      (openAt (piece (decide (t=0)) (!b)) (piece (decide (t≠m-1)) true)
        (piece (decide (m-2≠z)) (decide (t≠k+(m-2)))) i) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  unfold okay at w
  rw [show flag z (m-3)=decide (m-2≠z) by apply Bool.eq_iff_iff.mpr;simp [flag];omega]
  by_cases h:t=k+(m-2)
  · rw [show flag (t-k) (m-3)=false by simp [flag];omega,
      decide_eq_false (by omega : ¬t=0),decide_eq_true (by omega : t≠m-1),
      decide_eq_false (by omega : ¬t≠k+(m-2)),show i=7 by omega]
    exact high _ _
  rw [decide_eq_true h]
  rw [show flag (t-k) (m-3)=(!decide (t≤k)) by apply Bool.eq_iff_iff.mpr;simp [flag];omega]
  apply top
  by_cases s:t=0 ∨ t=m-1
  · exact .inl ⟨by omega,by apply Bool.eq_iff_iff.mpr;simp;omega,decide_eq_true (by omega)⟩
  rw [decide_eq_false (by omega : ¬t=0),decide_eq_true (by omega : t≠m-1)]
  by_cases f:t≤k
  · exact .inr (.inl ⟨by omega,rfl,rfl,decide_eq_true f⟩)
  exact .inr (.inr ⟨by omega,rfl,rfl,decide_eq_false f⟩)

theorem board (s : Bounds a c k m) (w : okay k m t) (e : g=a ∨ g=a-1)
    (l : 2≤z) (u : z≤m-2) (h : z=3 ∨ z%2=0)
    (f : Room a c (3*a) P)
    (q : ∀ i,i≤a → (P (3*a+i) ↔ face k m g t i ∧ i≠1 ∧ i≠z))
    (cap : ∀ y,P y → y≤4*a) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e
  have ow := w;unfold okay at ow
  have q0 : P (3*a) := (q 0 (by omega)).mpr (by unfold face;omega)
  have mid (j) (l:m+1≤j) (u:j<k+1) : CrestPass.hole a P j ↔ j=t := by
    unfold CrestPass.hole;rw [q _ (by omega)];unfold face;omega
  have few : pop (CrestPass.hole a P) (m+1) (k+1)=if m<t ∧ t≤k then 1 else 0 := by
    split
    · exact popSingle (by omega) (by omega) ((mid t (by omega) (by omega)).mpr rfl)
        (fun j l u=>(mid j l u).mp)
    exact pop0 (fun j l u p=>by have :=(mid j l u).mp p;omega)
  apply readBoard s.toSize s.e (by omega) f q0 cap (by rw [few];split <;> omega)
  intro n i hn hi _
  rw [few] at hi
  have r : (i=7 ∧ ¬(m<t ∧ t≤k)) ∨ ((i=15 ∨ i=16) ∧ m<t ∧ t≤k) := by
    split at hi <;> simp [CrestPass.rim] at hi <;> omega
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have mk (j) (l:1≤j) (u:j≤m) (b d : Bool) (p:P (3*a+j) ↔ b=true)
      (v:P (3*a+(k+j)) ↔ d=true) : joint a k P j=piece b d := by
    simp only [joint,piece,Joint.mk.injEq,Nat.add_assoc (3*a) k]
    exact ⟨Bool.eq_iff_iff.mpr (onB.trans p),onB.mpr (f.haveAt _ (by omega) (by omega)),
      Bool.eq_iff_iff.mpr (onB.trans v),onB.mpr (f.haveAt _ (by omega) (by omega))⟩
  have hi : joint a k P m=piece (decide (t=0)) (!ink P (4*a)) := by
    refine mk _ (by omega) (by omega) _ _ ?_ ?_
    · rw [q _ (by omega),decide_eq_true_eq];unfold face;omega
    rw [q _ (by omega),Bool.not_eq_true',offB,
      show 4*a=3*a+a by omega,q _ (by omega)]
    unfold face;omega
  have h1 : joint a k P (m-1)=piece (decide (t≠m-1)) true := by
    refine mk _ (by omega) (by omega) _ _ ?_ ?_
    · rw [q _ (by omega),decide_eq_true_eq];unfold face;omega
    rw [q _ (by omega)];unfold face;exact ⟨fun _=>rfl,fun _=>by omega⟩
  have h2 : joint a k P (m-2)=piece (decide (m-2≠z)) (decide (t≠k+(m-2))) := by
    apply mk _ (by omega) (by omega) <;> rw [q _ (by omega),decide_eq_true_eq] <;> unfold face <;> omega
  apply read (d:=t-k) l h (by omega)
  · intro j l u
    apply mk _ l (by omega) <;> rw [q _ (by omega),decide_eq_true_eq] <;> unfold face <;> omega
  rw [header,hn,show 3+2*(n+1)+2=m-1 by omega,show 3+2*(n+1)+1=m-2 by omega,
      show 5+2*n=m-3 by omega,hi,h1,h2]
  exact head s w _ l u i r
#print axioms board
end Spin
end Ends
end
end Screen.DuoPass.FanFifth
