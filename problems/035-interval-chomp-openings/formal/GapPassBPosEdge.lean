import GapPassBPos
import CrestPassShape
namespace Screen.Coast.Wing.BPos
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2700000
set_option maxRecDepth 5000
open Narrow GapPass.Bridge

variable (s:Bounds a c k n) (p:Path a c k n i j P)
include s p
theorem Path.edge (l:2≤x) (u:x≤n-2) (e:x%2=0) (d:x≠i) (g:max i x+1=j) :
    Answer a c P (3*a+x) (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let b:=min i x
  have r:2≤b ∧ b≤n-4 ∧ b%2=0 ∧ j=n-1 ∧
      ((x=n-2 ∧ b=i) ∨ (i=n-2 ∧ b=x)):=by unfold b;omega
  let T:=duo a c P (3*a+x) (4*a)
  have q (z) (u:z≤a) : T (3*a+z) ↔ z≠b ∧ z≠n-2 ∧ z≠a:=by
    unfold T duo cut D;rw [p.q _ u];omega
  refine ⟨(p.q _ (by omega)).mpr d,⟨(p.top _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,
    GapPass.Bridge.Crest.loss s (P:=T) (b:=b)
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),by omega,
      fun z w=>(q _ (by omega)).mpr (by omega),mt (q _ (by omega)).mp (by omega),
      ⟨mt (q _ (by omega)).mp (by omega),?_,?_⟩,fun z w t=>(q _ (by omega)).mpr (by omega),?_,?_⟩⟩
  · rw [q _ (by omega),q _ (by omega)];omega
  · intro z v w o;rw [q _ (by omega),q _ (by omega)];omega
  · intro z v;unfold T duo cut D
    by_cases h:z<5*a+1
    · rw [p.top _ v h];omega
    by_cases w:P z
    · have :=p.cap _ w;omega
    omega
  rw [Rim.popAdd _ (j:=2) (by omega) (by omega),pop0 (r:=2) (by intro z h w j;exact j ((q _ (by omega)).mpr (by omega))),
    countThree (i:=b) (j:=n-2) (x:=a) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro z v w;unfold CrestPass.hole;rw [q _ (by omega)];omega)]

#print axioms Path.edge
end
end Screen.Coast.Wing.BPos
