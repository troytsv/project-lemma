import GapPassEndpoint
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

variable (s : Bounds a c k n) (p : Lag a c k n i P)
include s p
theorem Lag.cross (l:1≤x) (u:x<i) (w:n+x≤t) (v:t≤k+i+1) :
    Answer a c P (3*a+t) (4*a+x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let T:=duo a c P (3*a+t) (4*a+x)
  have qt:=(p.q t (by omega)).mpr (by omega)
  have q (z) (e:z≤a) : T (3*a+z) ↔ z≠i ∧ z≠t := by
    unfold T duo cut D;rw [p.q _ e];omega
  refine ⟨qt,⟨(p.top _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    Narrow.xMatch (P:=T) s (CrestPass.kept s.toSize p.f (by omega) (by omega))
      ((q 0 (by omega)).mpr (by omega)) ((q 1 (by omega)).mpr (by omega))
      (by rw [show 4*a=3*a+a by omega,Nat.add_assoc (3*a) k n,q _ (by omega),q _ (by omega)];omega)
      ?_ ?_ ?_ ?_⟩
  · intro z h;have :=Lag.bound s p h.1.1;unfold T duo cut D at h;omega
  · let E : Board:=fun z=>z<4*a+i
    have g:=Narrow.Tandem.stripCount E (by omega : 4*a+1≤4*a+1)
      (by omega : 4*a+1≤4*a+i) (by omega : 4*a+i≤4*a+n+1) (by intro z j w;unfold E;omega)
    have d:=popDrop (P:=E) (Q:=T) (x:=4*a+x) (by omega : 4*a+1≤4*a+x)
      (by omega : 4*a+x<4*a+n+1) (by unfold E;omega)
      (by intro z j w;unfold T E duo cut D;rw [Lag.upper p (by omega) (by omega)];omega)
    omega
  · rw [popEq (Q:=CrestPass.hole a (cut a c P (3*a+t))) (by
      intro z j w;unfold CrestPass.hole;apply not_congr;exact and_iff_left (by unfold D;omega)),
      ←Narrow.toggle (a:=a) (by omega) (by omega) qt c,Lag.debt s p]
  exact maxTwo (i:=t) (j:=t) (by
    intro z l r h;unfold CrestPass.hole at h;rw [q z (by omega)] at h;omega)

#print axioms Lag.cross
end
end Screen.Coast.GapPass
