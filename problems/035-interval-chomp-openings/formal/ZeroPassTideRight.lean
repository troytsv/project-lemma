import ZeroPassTidePool
import CoastPassHRillLaw
namespace Screen.DuoPass.FifthHigh.Tide
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

variable (s : Bounds a c k m) (p : Pool a c k m P)
include s p

theorem Pool.rightMoves (guard:Film.High.NestLaw a c k m) (l:2≤i) (u:i≤m-4) (e:i=2 ∨ i%2=1) :
    Answer a c P (3*a+i) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e

  let R:=duo a c P (3*a+i) (3*a+1)
  have q:=(p.q i (by omega)).mpr (by omega)
  have t:=(p.q 1 (by omega)).mpr (by omega)
  refine ⟨q,⟨t,by unfold D;omega⟩,Film.High.Rill.loss (P:=R) (h:=m-2) (g:=i) s (by omega)
    (fun _=>guard) ⟨kept s.toSize p.f (by omega) (by omega),l,by omega,by omega,?_,?_,?_⟩⟩
  · intro z v;unfold R;rw [duo_eq,p.q _ v];unfold Gone D;omega
  · intro z v b;have :=p.cap _ v.1.1;have q:=v.1.2;have :=v.2;unfold D at q this;omega
  unfold ys
  rw [Rim.popAdd _ (j:=4*a+k+i+1) (by omega) (by omega),pop0 (by
    intro z a b v;exact v.1.2 (by unfold D;omega)),Nat.zero_add,popEq (Q:=P) (by
    intro z a b;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
  exact p.right i (by omega) (by omega)

#print axioms Pool.rightMoves
end
end Screen.DuoPass.FifthHigh.Tide
