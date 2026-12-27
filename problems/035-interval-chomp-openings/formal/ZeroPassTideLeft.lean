import ZeroPassTidePool
namespace Screen.DuoPass.FifthHigh.Tide
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

variable (s : Bounds a c k m) (p : Pool a c k m P)
include s p

theorem Pool.lowerPair (l:4≤i) (u:i≤m-4) (e:i%2=0)
    (w:j=m ∨ (k+i≤j ∧ j≤k+(i+1))) :
    Answer a c P (3*a+i) (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=duo a c P (3*a+i) (3*a+j)
  have low(z) (r:z≤a) : R (3*a+z) ↔ z≠k+(m-2) ∧ z≠k+m ∧ z≠i ∧ z≠j := by
    unfold R;rw [duo_eq,p.q z r];unfold Gone D;omega
  have cap(z) (h:R z) : z<4*a+i := by
    have :=p.cap _ h.1.1;have b:=h.1.2;have :=h.2;unfold D at b this;omega
  have q:=(p.q i (by omega)).mpr (by omega)
  have g:=(p.q j (by omega)).mpr (by omega)
  refine ⟨q,⟨g,by unfold D;omega⟩,Shelf.loss s (P:=R)
    ⟨kept s.toSize p.f (by omega) (by omega),(low 0 (by omega)).mpr (by omega),
     (low 1 (by omega)).mpr (by omega),fun t b d=>(low t (by omega)).mpr (by omega),
     by rw [low _ (by omega)];omega,(low _ (by omega)).mpr (by omega),
     by rw [low _ (by omega)];omega,
     by rw [show 4*a=3*a+a by omega,low _ (by omega)];omega,
     fun t r=>by have :=cap _ r;omega,
     Narrow.two (by omega) (by omega) (by omega) (by omega) q g (by omega) (p.even s) c,?_⟩⟩
  rw [Rim.popAdd _ (j:=4*a+i) (by omega) (by omega),pop0 (l:=4*a+i) (by
    intro z b d h;have :=cap _ h;omega),Nat.add_zero,popEq (Q:=P)]
  · exact p.left i l u e
  intro z v t;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega

theorem Pool.clear (l:m-3≤i) (u:i≤k+2) :
    Answer a c P (3*a+i) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=duo a c P (3*a+i) (3*a+1)
  have q:=(p.q i (by omega)).mpr (by omega)
  have g:=(p.q 1 (by omega)).mpr (by omega)
  have low(z) (r:z≤a) : R (3*a+z) ↔ z≠k+(m-2) ∧ z≠k+m ∧ z≠i ∧ z≠1 := by
    unfold R;rw [duo_eq,p.q z r];unfold Gone D;omega
  refine ⟨q,⟨g,by unfold D;omega⟩,exposed (P:=R) s (kept s.toSize p.f (by omega) (by omega))
    ((low 0 (by omega)).mpr (by omega)) ?_ (by rw [low _ (by omega)];omega)
    ((low _ (by omega)).mpr (by omega)) (by rw [low _ (by omega)];omega)
    (Narrow.two (by omega) (by omega) (by omega) (by omega) q g (by omega) (p.even s) c) ?_⟩
  · intro z h;have :=p.cap _ h.1.1;have b:=h.1.2;have :=h.2;unfold D at b this;omega
  apply maxTwo (i:=i) (j:=i)
  intro t b r h;rw [CrestPass.hole,low _ (by omega)] at h;omega

#print axioms Pool.lowerPair
#print axioms Pool.clear
end
end Screen.DuoPass.FifthHigh.Tide
