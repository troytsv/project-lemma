import GapPassCross
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass DuoPass.FifthHigh

variable (s : Bounds a c k n) (p : Lag a c k n i P)
include s p
theorem Lag.outer (h:LowCap a c k n) (l:k+i+2≤t) (u:t≤k+n) (e:(t-k)%2=0) :
    Answer a c P (3*a+t) (3*a+(t+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let T:=duo a c P (3*a+t) (3*a+(t+1))
  have pt:=(p.q t (by omega)).mpr (by omega)
  have pc:cut a c P (3*a+t) (3*a+(t+1)):=⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩
  have q (z) (v:z≤a) : T (3*a+z) ↔ z≠i ∧ z≠t ∧ z≠t+1 := by
    unfold T duo cut D;rw [p.q _ v];omega
  have top (z) (v:4*a<z) (r:z<5*a) : T z ↔ z<4*a+i ∨ 4*a+k+i<z ∧ z<4*a+t := by
    unfold T duo cut D;rw [Lag.upper p (by omega) r];omega
  refine ⟨pt,pc,tower (b:=i) (P:=T) s h
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),by omega,
      (q 0 (by omega)).mpr (by omega),(q 1 (by omega)).mpr (by omega),
      fun _=>⟨(q 2 (by omega)).mpr (by omega),(q 3 (by omega)).mpr (by omega)⟩,
      mt (q i (by omega)).mp (by omega),
      by rw [show 4*a=3*a+a by omega,Nat.add_assoc (3*a) k n,q _ (by omega),q _ (by omega)];omega,
      fun z l u=>(top z l (by omega)).mpr (by omega),?_,?_,?_⟩⟩
  · intro z w g;have :=Lag.bound s p g.1.1;unfold T duo cut D at g;omega
  · unfold hs T duo
    rw [←Narrow.toggle (a:=a) (by omega) (by omega) pc c,
        ←Narrow.toggle (a:=a) (by omega) (by omega) pt c,Lag.debt s p]
  unfold ys
  rw [Narrow.Tandem.stripCount T (by omega : 4*a+k+1≤4*a+k+i+1)
    (by omega : 4*a+k+i+1≤4*a+t) (by omega)
    (by intro z j w;rw [top z (by omega) w];omega)];omega

#print axioms Lag.outer
end
end Screen.Coast.GapPass
