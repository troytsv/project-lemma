import GapPassStripe
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open DuoPass DuoPass.Y

variable (s : Bounds a c k n) (b : Stripe a c k n P)
include s b

theorem Stripe.side : Answer a c P (3*a+1) (5*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let T:=duo a c P (3*a+1) (5*a)
  refine ⟨(b.q 1 (by omega)).mpr (by omega),⟨b.last,by unfold D;omega⟩,?_⟩
  have t (z) (l : 3≤z) (r : z≤a) : T (3*a+z):=
    ⟨⟨(b.q z r).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  refine (Y.even s (Y.Cycle.noY s)).smooth (P:=T) (CrestPass.kept s.toSize b.f (by omega) (by omega))
    ⟨⟨(b.q 0 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    (fun p=>p.1.2 (.inl rfl)) (fun p=>(b.q 2 (by omega)).mp p.1.1 rfl)
    ?_ ⟨?_,?_,fun _ l r=>t _ (by omega) (by omega)⟩ ⟨3,by omega,by omega,fun _ l r=>t _ l (by omega)⟩ ?_
  · intro z p
    have z₁:=p.1.2;have z₂:=p.2;unfold D at z₁ z₂
    have :=b.cap z p.1.1;omega
  · intro j l r _
    rw [Nat.add_assoc (3*a) j 1]
    exact iff_of_true (t _ l (by omega)) (t _ (by omega) (by omega))
  · intro j l r _
    rw [Nat.add_assoc (3*a+k) j 1,Nat.add_assoc (3*a) k j,Nat.add_assoc (3*a) k (j+1)]
    exact iff_of_true (t _ (by omega) (by omega)) (t _ (by omega) (by omega))
  rw [popEq (Q:=P) (by intro z l r;unfold T duo cut;rw [and_iff_left (by unfold D;omega),and_iff_left (by unfold D;omega)])]
  exact Stripe.parity s b

theorem Stripe.exitEven (l : n<j) (u : j≤a)
    (e : pop (cut a c P (3*a+j)) (4*a+k+3) (5*a)%2=0) :
    Answer a c P (3*a+j) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine ⟨(b.q j u).mpr (by omega),⟨b.one,by unfold D;omega⟩,
    Y.single (j:=j) s (CrestPass.kept s.toSize b.f (by omega) (by omega)) ?_ ?_ (by omega) u ?_⟩
  · intro z p
    have z₁:=p.1.2;have z₂:=p.2;unfold D at z₁ z₂
    have :=b.cap z p.1.1;omega
  · rw [popEq (Q:=cut a c P (3*a+j)) (by intro z l r;exact and_iff_left (by unfold D;omega))]
    exact e
  intro t r
  unfold duo cut D;rw [b.q _ r];omega

theorem Stripe.atZero : Answer a c P (4*a) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  rw [show 4*a=3*a+a by omega]
  rw [show 3*a+a+1=4*a+1 by omega]
  apply Stripe.exitEven s b (by omega) (by omega)
  rw [popEq (Q:=P) (by intro z l r;exact and_iff_left (by unfold D;omega))]
  exact Stripe.parity s b

#print axioms Stripe.side
#print axioms Stripe.exitEven
#print axioms Stripe.atZero
end
end Screen.Coast.GapPass
