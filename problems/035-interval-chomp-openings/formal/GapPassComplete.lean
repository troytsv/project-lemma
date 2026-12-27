import GapPassChain
import ZeroPassPaired
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

theorem wide (s : Bounds a c k n) (p : Lag a c k n i P) : Loss a c off P :=
  Lag.winReply s p (fun {_}=>DuoPass.FifthHigh.paired s)

theorem lag (s : Bounds a c k n) (f : Room a c (3*a) P)
    (d : Screen.slot n i) (l : 1≤j) (u : j<i)
    (q : ∀ t, t<a → (P (3*a+t) ↔ t≠i))
    (top : ∀ t, P (4*a+t) ↔ t<i ∨ k+i<t ∧ t<a ∨ a≤t ∧ t<a+i ∧ t≠a+j) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  unfold Screen.slot at d
  by_cases e:i=2
  · subst i;have : j=1:=by omega
    subst j;exact lagTwo s f q top
  refine wide s (i:=i) ⟨f,by omega,?_,by intro t v;rw [top];omega,
    by rw [show 5*a=4*a+a by omega,top];omega,?_,?_⟩
  · intro t v
    by_cases r:t<a
    · exact q _ r
    rw [show 3*a+t=4*a+0 by omega,top];omega
  · intro z h
    by_cases o:4*a≤z
    · obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le o
      rw [top] at h;omega
    omega
  have h:=popDrop (P:=fun _=>True) (Q:=P) (by omega : 5*a+1≤5*a+j) (by omega : 5*a+j<5*a+i)
    trivial (by
      intro z r w
      obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a≤z by omega)
      rw [top,true_and];omega)
  rw [popfull (P:=fun _=>True) (fun _ _ _=>trivial)] at h
  omega

theorem gaps (s : Bounds a c k n) : Gaps a c k n :=
  ⟨fun {_}=>GapPass.pair s,fun {_ _ _} f d l u _=>lag s f d l u⟩

#print axioms wide
#print axioms lag
#print axioms gaps
end
end Screen.Coast.GapPass
