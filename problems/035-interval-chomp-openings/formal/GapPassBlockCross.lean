import CoastPassShift
import GapPassBlockStart
namespace Screen.Coast.Cross.Block
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open CrestPass

open GapPass
variable {ℓ : Nat}

variable (s : Bounds a c k n) (p : Late a c n P)
include s p
theorem Late.cross (l:1≤x) (u:x<n) (w:n+x≤t) (v:t≤a) (c':x=1 ∨ t<k) :
    Answer a c P (3*a+t) (4*a+x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let T:=duo a c P (3*a+t) (4*a+x)
  have qt:=(p.q t v).mpr (by omega)
  have q (z) (e:z≤a) : T (3*a+z) ↔ z≠n ∧ z≠t := by
    unfold T duo cut D;rw [p.q _ e];omega
  have cap (z) (h:T z) : z≤4*a ∨ (4*a+1≤z ∧ z<4*a+n ∧ z≠4*a+x):=by
    have :=p.bound s h.1.1;unfold T duo cut D at h;omega
  have hi (j) (l:1≤j) (r:j≤n) : T (4*a+j) ↔ j<n ∧ j≠x:=by
    unfold T duo cut D;rw [p.top _ (by omega)];omega
  have low:Room a c (3*a) T:=CrestPass.kept s.toSize p.f (by omega) (by omega)
  have z0:=(q 0 (by omega)).mpr (by omega)
  have z1:=(q 1 (by omega)).mpr (by omega)
  have few:pop (CrestPass.hole a T) (n+1) (k+1)≤2:=by
    exact maxTwo (i:=t) (j:=t) (by
      intro z l r h;unfold CrestPass.hole at h;rw [q z (by omega)] at h;omega)
  have d:pop (CrestPass.hole a T) 1 (a+1)%2=0:=
    Narrow.oddPlus (by omega) (by omega) qt (by omega) (by rw [p.debt s]) c
  refine ⟨qt,⟨(p.top _ (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩
  change Loss a c off T
  rcases c' with rfl|g
  · refine Narrow.xEven s low z0 z1 (fun z h=>by have :=cap _ h;omega) ?_ d few
    rw [Narrow.Tandem.stripCount T (by omega : 4*a+2≤4*a+2) (by omega : 4*a+2≤4*a+n)
      (by omega) (by
        intro z l u;obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
        rw [hi _ (by omega) (by omega)];omega)];omega
  refine Narrow.xMatch s low z0 z1
    (by rw [show 4*a=3*a+a by omega,Nat.add_assoc (3*a) k n,q _ (by omega),q _ (by omega)];omega)
    (fun z h=>by have :=cap _ h;omega) ?_ d few
  rw [Narrow.holeCount T (t:=4*a+n) (i:=4*a+x) (by omega) (by omega) (by omega)
      (by intro z l u;obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤z)
          rw [hi _ (by omega) (by omega)];omega)]
  split <;> omega

theorem Late.high (lx:5*a<x) (ly:5*a<y) (px:P x) (py:P y) (ne:y≠x) :
    Late a c n (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  
  have r:=p.cap x px;have u:=p.cap y py
  have pc:cut a c P x y:=⟨py,by unfold D;omega⟩
  refine ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),
    by intro z w;unfold duo cut D;rw [p.q _ w];omega,
    by intro z w;unfold duo cut D;rw [p.top _ w];omega,
    ⟨⟨p.b,by unfold D;omega⟩,by unfold D;omega⟩,fun z h=>p.cap z h.1.1,?_,fun g=>p.no1 g.1.1⟩
  have d:=popDrop (P:=P) (Q:=cut a c P x) (by omega : 5*a+1≤x) r px (by
    intro z j w;unfold cut D;exact and_congr_right fun _=>by omega)
  have g:=popDrop (P:=cut a c P x) (Q:=duo a c P x y) (by omega : 5*a+1≤y) u pc
    (by intro z j w;exact and_congr_right fun _=>by unfold D;omega)
  have :=p.be;omega


#print axioms Late.cross
#print axioms Late.high
end
end Screen.Coast.Cross.Block
