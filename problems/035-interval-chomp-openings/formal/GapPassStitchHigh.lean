import GapPassStitchBase
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

namespace Pivot
variable {v b : Nat}

variable (s:Bounds a c k n) (p:Edge a c k n v b P)
include s p
theorem Edge.exit (l:n≤i) (u:i<a) (w:1≤x) (r:x<b) (g:x=1 ∨ i=k+n) :
    Answer a c P (3*a+i) (4*a+x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let T:=duo a c P (3*a+i) (4*a+x)
  have z:=p.upper _ l u
  have eq (j) (e:j≤4*a): T j ↔ P j ∧ j≠3*a+i:=by
    unfold T duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  have top (j) (e:4*a<j) : T j ↔ j<4*a+b ∧ j≠4*a+x:=by
    unfold T duo cut D;rw [p.top _ (by omega)];omega
  have f:Room a c (3*a) T:=CrestPass.kept s.toSize p.f (by omega) (by omega)
  have z0:=(eq (3*a) (by omega)).mpr ⟨p.first 0 (by omega),by omega⟩
  have z1:=(eq (3*a+1) (by omega)).mpr ⟨p.first 1 (by omega),by omega⟩
  have d:pop (CrestPass.hole a T) 1 (a+1)%2=0:=by
    rw [popEq (Q:=CrestPass.hole a (cut a c P (3*a+i))) (by
      intro z j w;unfold CrestPass.hole;apply not_congr;exact and_iff_left (by unfold D;omega)),
      ←Narrow.toggle (a:=a) (by omega) (by omega) z c];have :=p.odd;omega
  have few:pop (CrestPass.hole a T) (n+1) (k+1)≤2:=by
    apply maxTwo (i:=i) (j:=i)
    intro j l u h;unfold CrestPass.hole at h
    rw [eq _ (by omega),and_iff_right (p.upper _ (by omega) (by omega))] at h;omega
  refine ⟨z,⟨(p.top _ (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩
  change Loss a c off T
  rcases g with rfl|g
  · refine Narrow.xEven s f z0 z1 ?_ ?_ d few
    · intro j q;by_cases v:4*a<j
      · have :=(top _ v).mp q;omega
      omega
    rw [Narrow.Tandem.stripCount T (by omega : 4*a+2≤4*a+2) (by omega : 4*a+2≤4*a+b)
        (by omega) (by intro j l w;rw [top _ (by omega)];omega)];omega
  refine Narrow.xMatch s f z0 z1 ?_ ?_ ?_ d few
  · rw [eq _ (by omega),eq _ (by omega),p.top _ (by omega)];omega
  · intro j q;by_cases v:4*a<j
    · have :=(top _ v).mp q;omega
    omega
  have h:=popDrop (P:=fun z=>z<4*a+b) (Q:=T) (show 4*a+1≤4*a+x by omega)
    (show 4*a+x<4*a+n+1 by omega) (by omega) (fun z l _=>top _ l)
  rw [Narrow.Tandem.stripCount (fun z=>z<4*a+b) (b:=4*a+1) (t:=4*a+b) (by omega) (by omega) (by omega)
    (by intros;omega)] at h
  omega

#print axioms Edge.exit
end Pivot
end
end Screen.Coast.GapPass
