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

theorem Stripe.oddPlace (l : n<j) (u : j<a)
    (e : pop (cut a c P (3*a+j)) (4*a+k+3) (5*a)%2≠0) :
    ∃ h, 4≤h ∧ h≤n ∧ h%2=0 ∧ j=k+h := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  obtain ⟨z,lz,uz,pt⟩:=popPoint (show pop (cut a c P (3*a+j)) (4*a+k+3) (5*a)≠0 by omega)
  have d:=pt.2;unfold D at d
  obtain ⟨h,rfl⟩:=Nat.exists_eq_add_of_le (show k≤j by omega)
  refine ⟨h,by omega,by omega,?_,rfl⟩
  apply Classical.byContradiction;intro h'
  apply e
  rw [show 5*a=4*a+k+(n+1) by omega]
  refine stripeCount s (by omega) (Nat.le_refl _) (by omega) ?_
  intro i l' u' o
  unfold cut D
  rw [b.rowY i l' (by omega) o]
  exact and_congr_right fun _=>by omega

theorem Stripe.exitOdd (l : 4≤i) (u : i≤n) (o : i%2=0)
    (e : pop (cut a c P (3*a+(k+i))) (4*a+k+3) (5*a)%2≠0) :
    Answer a c P (3*a+(k+i)) (3*a+(k+i+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let T:=duo a c P (3*a+(k+i)) (3*a+(k+i+1))
  have q (z) (r : z≤a) : T (3*a+z) ↔ z≠2 ∧ z≠k+i ∧ z≠k+i+1 := by
    unfold T duo cut D;rw [b.q _ r];omega
  refine ⟨(b.q _ (by omega)).mpr (by omega),⟨(b.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    Y.odd (P:=T) s (CrestPass.kept s.toSize b.f (by omega) (by omega))
      ((q 0 (by omega)).mpr (by omega)) ((q 1 (by omega)).mpr (by omega))
      (fun p=>((q 2 (by omega)).mp p).1 rfl) ?_
      ⟨⟨b.one,by unfold D;omega⟩,by unfold D;omega⟩ ⟨?_,?_,fun _ v r=>(q _ (by omega)).mpr (by omega)⟩ ?_⟩
  · intro z p
    have z₁:=p.1.2;unfold D at z₁
    have :=b.cap z p.1.1;omega
  · intro j v r o'
    rw [Nat.add_assoc (3*a) j 1,q _ (by omega),q _ (by omega)];omega
  · intro j v r o'
    rw [Nat.add_assoc (3*a+k) j 1,Nat.add_assoc (3*a) k j,Nat.add_assoc (3*a) k (j+1),
      q _ (by omega),q _ (by omega)];omega
  rw [popEq (Q:=cut a c P (3*a+(k+i))) (by
    intro z v r
    exact ⟨fun p=>p.1,fun p=>⟨p,by have :=p.2;unfold D at this ⊢;omega⟩⟩)]
  omega
#print axioms Stripe.oddPlace
#print axioms Stripe.exitOdd
end
end Screen.Coast.GapPass
