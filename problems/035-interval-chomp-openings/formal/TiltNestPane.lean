import TiltNestGarden
import TiltNestWeave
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



structure Pane (a c k m h t : Nat) (d : Mode) (P : Board) : Prop where
  f : Ready a c P
  cap : ∀ z, P z → z<4*a
  d0 : ∀ z,z<a → (P (2*a+z) ↔ z≤k+t)
  q0 : P (3*a)
  q1 : ¬P (3*a+1)
  band : ∀ z,h≤z → z≤k → (P (3*a+z) ↔ (d≠.low ∨ z≠h) ∧ (d≠.high ∨ z≠m+1))
  hh : ¬P (3*a+k+h)
  early : ∀ z,1≤z → z≤3 → P (3*a+k+z)
  dark : ∀ z,t<z → z≤m → ¬P (3*a+k+z)
  pair : ∀ z,h<z → z≤t → z%2=0 → (P (3*a+k+z) ↔ P (3*a+k+(z-1)))
  lowN : lo a P (h-1)%2=d.lowN
  highN : hi a k P (h-1)=d.highN

theorem Pane.loss {d : Mode} (s : Bounds a c k m) (u : Pane a c k m h t d P)
    (l : 6≤h) (b : h≤t) (w : t≤m-2) (e : h%2=0) (o : t%2=0) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have dq (i) (r : i≤k) : P (2*a+i) := (u.d0 _ (by omega)).mpr (by omega)
  have du (i) (r : i≤t) : P (2*a+k+i) := by rw [Nat.add_assoc];exact (u.d0 _ (by omega)).mpr (by omega)
  have qa (i) (y : h<i) (r : i≤m) : P (3*a+i) :=
    (u.band _ (by omega) (by omega)).mpr ⟨.inr (by omega),.inr (by omega)⟩
  have tip' : Profile.tip a P=Profile.right := by
    simp only [Profile.tip,Profile.right,Tip.mk.injEq,onB,offB]
    exact ⟨dq 0 (by omega),u.q0,fun p=>by have :=u.cap _ p;omega⟩
  have edge : Edge a k m P Profile.both Profile.both (if d=.high then lit else Profile.both) := by
    intro i z r
    by_cases v : i=m+1 ∧ d=.high
    · rw [ite_eq_right (by omega),ite_eq_left v.1,ite_eq_left v.2,slotLit,
        u.band _ (by omega) r,v.2,v.1]
      exact ⟨by simp,dq _ (by omega)⟩
    have eq : P (3*a+i) := (u.band _ (by omega) r).mpr
      ⟨.inr (by omega),by by_cases j:i=m+1;exact .inl (fun e=>v ⟨j,e⟩);exact .inr j⟩
    split
    · exact slotBoth.mpr ⟨eq,dq _ r⟩
    split
    · next j=>rw [ite_eq_right (fun w=>v ⟨j,w⟩)];exact slotBoth.mpr ⟨eq,dq _ r⟩
    exact slotBoth.mpr ⟨eq,dq _ r⟩
  obtain ⟨n,hn⟩ : ∃ n,3+2*n+3=m := ⟨(m-6)/2,by omega⟩
  obtain ⟨r,hr⟩ : ∃ r,4+2*r=t := ⟨(t-4)/2,by omega⟩
  obtain ⟨j,hj⟩ : ∃ j,4+2*j=h := ⟨(h-4)/2,by omega⟩
  apply (transfer s u.f u.cap tip' edge (s':=12) (d:=d.start) (by decide +kernel)
    (by decide +kernel) (by cases d <;> decide +kernel) hn).mpr
  refine field n r j d hr hj b (by omega) ?_ ?_ ?_ ?_
  · rw [joint,onB.mpr (dq _ (by omega)),offB.mpr u.hh,onB.mpr (du _ b)]
    have q:=u.band h (by omega) (by omega)
    cases d
    · rw [onB.mpr (q.mpr ⟨.inl (by decide),.inl (by decide)⟩)];rfl
    · rw [offB.mpr (by rw [q];simp)];rfl
    rw [onB.mpr (q.mpr ⟨.inl (by decide),.inr (by omega)⟩)];rfl
  · intro i z a0
    have dark : ¬P (2*a+k+i) := by rw [Nat.add_assoc,u.d0 _ (by omega)];omega
    rw [joint,onB.mpr (qa _ (by omega) (by omega)),onB.mpr (dq _ (by omega)),
        offB.mpr (u.dark _ z (by omega)),offB.mpr dark];rfl
  · intro y p
    refine poolRead j ?_ (fun _ _ l=>glyphAt (dq _ (by omega)) (du _ (by omega))) ?_ ?_ ?_
    · rwa [show 3+2*j=h-1 by omega,u.lowN,u.highN]
    · rw [joint,offB.mpr u.q1,onB.mpr (dq _ (by omega)),onB.mpr (u.early _ (by omega) (by omega)),
        onB.mpr (du _ (by omega))];rfl
    · intro i y z
      rw [joint,onB.mpr (dq _ (by omega)),onB.mpr (u.early _ (by omega) (by omega)),
        onB.mpr (du _ (by omega))]
      cases ink P (3*a+i) <;> decide
    apply pop0;intro i y z p;apply p;rw [show 3*a+i=3*a+k+(i-k) by omega];exact u.early _ (by omega) (by omega)
  intro i z v ev
  have inkEq : ink P (3*a+k+i)=ink P (3*a+k+(i-1)) := by
    by_cases y:P (3*a+k+i)
    · rw [onB.mpr y,onB.mpr ((u.pair _ z v ev).mp y)]
    rw [offB.mpr y,offB.mpr (mt (u.pair _ z v ev).mpr y)]
  simp only [joint,onB.mpr (qa i z (by omega)),onB.mpr (qa (i-1) (by omega) (by omega)),
    onB.mpr (dq i (by omega)),onB.mpr (dq (i-1) (by omega)),onB.mpr (du i v),
    onB.mpr (du (i-1) (by omega)),inkEq]
  cases ink P (3*a+k+(i-1)) <;> decide
#print axioms Pane.loss

end Croft
end
end Screen.DuoPass.FifthHigh

