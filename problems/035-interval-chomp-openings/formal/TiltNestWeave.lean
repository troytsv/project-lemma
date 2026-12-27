import TiltNestPlan
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Croft
open UpperShelf
open Screen.Coast
variable {a c k m n r i j h g l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 570000


def Phase (d : Mode) (i h x : Nat) (z : Joint) : Prop :=
  if i=h then (x,d.lowN,d.highN)∈pool else (x,z)∈d.states

theorem weave {F : Nat → Joint} (n b : Nat) (d : Mode)
    (e : 4+2*b=h) (l : b≤n)
    (z : F h=d.body)
    (close : ∀ y,(y,d.lowN,d.highN)∈pool → CrestRead.inside F Profile.right b y=1)
    (pairs : ∀ i,h<i → i≤4+2*n → i%2=0 → F i=F (i-1) ∧ F i∈[solid,Profile.first])
    (p : Phase d (4+2*n) h x (F (4+2*n))) :
    CrestRead.inside F Profile.right n x=1 := by
  induction n generalizing x with
  | zero =>
    have h₀:b=0:=by omega
    subst b;apply close
    rwa [Phase,ite_eq_left (by omega)] at p
  | succ n ih =>
    by_cases r : b=n+1
    · subst b;apply close
      rwa [Phase,ite_eq_left (by omega)] at p
    rw [Phase,ite_eq_right (by omega)] at p
    have f :=(pairs _ (by omega : h<4+2*(n+1)) (by omega) (by omega)).1
    rw [show 4+2*(n+1)-1=3+2*n+2 by omega] at f
    rw [CrestRead.inside,←f,show 3+2*n+1=4+2*n by omega]
    refine ih (by omega) (fun i l b t=>pairs _ l (by omega) t) ?_
    unfold Phase
    split
    · next y=>rw [y,z];exact d.exit p
    exact d.next p (pairs _ (by omega) (by omega) (by omega)).2

theorem field {F : Nat → Joint} (n r b : Nat) (d : Mode)
    (t' : 4+2*r=t) (h' : 4+2*b=h) (l : h≤t) (u : r≤n)
    (z : F h=d.body) (clear : ∀ i,t<i → i≤3+2*n+3 → F i=lost true)
    (close : ∀ y,(y,d.lowN,d.highN)∈pool → CrestRead.inside F Profile.right b y=1)
    (pairs : ∀ i,h<i → i≤t → i%2=0 → F i=F (i-1) ∧ F i∈[solid,Profile.first]) :
    CrestRead.inside F Profile.right n (header n F d.start)=1 := by
  have hand : F t=solid ∨ F t=Profile.first ∨ F t=Profile.pair ∨ F t=lost true := by
    by_cases e : t=h
    · rw [e,z];cases d <;> simp [Mode.body]
    have :=(pairs t (by omega) (by omega) (by omega)).2
    simp at this;exact this.imp_right Or.inl
  subst t
  rw [clip n r (by cases d <;> simp [Mode.start]) u clear hand]
  refine weave r b d h' (by omega) z close pairs ?_
  unfold Phase
  split
  · next y=>rw [y,z];exact d.opening
  exact d.beginning (pairs _ (by omega) (by omega) (by omega)).2
#print axioms field

end Croft
end
end Screen.DuoPass.FifthHigh

