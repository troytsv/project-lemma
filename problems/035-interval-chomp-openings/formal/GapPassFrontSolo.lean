import CoastPassExitA
import ZeroPassBend
import CoastPassLagOdd
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000

open CrestPass

open Narrow
namespace Solo


structure Single (a c k n i t : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  l : 3≤i
  o : i%2=1
  g : i<t
  u : t≤n+1
  low : P (4*a+i)
  high : P (4*a+k+t)
  cap : ∀ z, P z → z≤4*a ∨ 4*a+i≤z ∧ z<4*a+t ∨ z=4*a+k+t
  odd : pop P (4*a+2) (4*a+n+1)%2=1
  hs : pop (hole a P) 1 (a+1)%2=1
  same : t<n → (P (4*a) ↔ P (3*a+k+n))

theorem Single.q (s : Bounds a c k n) (h : Single a c k n i t P) (j) (l : j≤i) :
    P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.g;have :=h.u
  exact Islands.down s h.f h.low (by omega) (by unfold D;omega)

theorem Single.mid (s : Bounds a c k n) (h : Single a c k n i t P)
    (j) (l : t≤j) (u : j≤k+t) : P (3*a+j) := by
  have :=s.sum
  exact Islands.down s h.f h.high (by omega) (by unfold D;omega)

def loose (k n i t j : Nat) := i<j ∧ j≤k+n+1 ∧ (j<t ∨ k+t<j) ∧ (n≤t ∨ j<k+n)

theorem spare (s : Bounds a c k n) (f : Room a c (3*a) P) (l : 3≤i) (o : i%2=1)
    (g : i<t) (u : t≤n+1) (low : P (4*a+i)) (high : P (4*a+k+t))
    (hs : pop (hole a P) 1 (a+1)%2=0) (same : t<n → (P (4*a) ↔ P (3*a+k+n))) :
    ∃ j, loose k n i t j ∧ P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let F:=hole a P
  have b : pop F 1 (i+1)=0 := by
    apply pop0; intro j l u v;exact v (Islands.down s f low (by omega) (by unfold D;omega))
  have e : pop F t (k+t+1)=0 := by
    apply pop0; intro j l u v;exact v (Islands.down s f high (by omega) (by unfold D;omega))
  apply Classical.byContradiction;intro v
  have free (j) (b : loose k n i t j) : F j := fun p=>v ⟨j,b,p⟩
  have d : pop F (i+1) t=t-(i+1) := by
    apply popfull; intro j l u;exact free _ (by unfold loose;omega)
  change pop F 1 (a+1)%2=0 at hs
  rw [Rim.popAdd _ (by omega : 1≤i+1) (by omega),b,
      Rim.popAdd _ (by omega : i+1≤t) (by omega),d,
      Rim.popAdd _ (by omega : t≤k+t+1) (by omega),e] at hs
  by_cases w : n≤t
  · rw [popfull (by intro j l u;exact free _ (by unfold loose;omega))] at hs
    omega
  have par : bit F (k+n)=bit F a := by
    have eq : F (k+n) ↔ F a := by
      unfold F CrestPass.hole;rw [show 3*a+a=4*a by omega,←Nat.add_assoc,same (by omega)]
    unfold bit;rw [propext eq]
  rw [Rim.popAdd _ (by omega : k+t+1≤k+n) (by omega),
    popfull (r:=k+n) (by intro j l u;exact free _ (by unfold loose;omega)),
    grow _ (by omega), show pop F (k+n) a=bit F (k+n) by
      rw [show a=k+n+1 by omega]
      rw [grow _ (by omega),pop0 (by intro z u v;omega),Nat.zero_add],par] at hs
  omega

#print axioms spare
end Solo
end
end Screen.Coast.GapPass
