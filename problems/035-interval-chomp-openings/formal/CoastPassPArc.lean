import CoastPassPGuard
import DuoPassYComplete
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

theorem pArc (s:Bounds a c k n) (f:Room a c (4*a+1) P) (l:2≤i) (u:i+2≤n) (e:i%2=0)
    (full:∀ z,4*a<z → z<4*a+i → P z) (d:j=n-1 ∨ j=n)
    (right:∀ z,4*a+k+i<z → z≤5*a → (P z ↔ z<5*a ∧ z≠4*a+k+j))
    (one:P (5*a+1)) (ev:pop P (5*a+2) (5*a+i)%2=0) :
    Answer a c P (3*a+i) (5*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=duo a c P (3*a+i) (5*a+1)
  have g:Room a c (3*a) P:=⟨f.toReady,fun z l u=>f.haveAt _ l (by omega)⟩
  have kept:Room a c (3*a) R:=CrestPass.kept s.toSize g (by omega) (by omega)
  have q (z) (t:z≤a) : R (3*a+z) ↔ z≠i:=by
    unfold R duo cut D;rw [and_iff_right (f.haveAt (3*a+z) (by omega) (by omega))];omega
  have top (z) (v:4*a≤z) (w:z<5*a+2) :
    R z ↔ z<4*a+i ∨ 4*a+k+i<z ∧ z<5*a ∧ z≠4*a+k+j:=by
    unfold R duo cut D
    by_cases b:z<4*a+i
    · have p:P z:=by
        by_cases o:z=4*a
        · exact f.haveAt z (by omega) (by omega)
        exact full _ (by omega) b
      rw [and_iff_right p];omega
    by_cases m:4*a+k+i<z ∧ z≤5*a
    · rw [right z m.1 m.2];omega
    exact iff_of_false (by intro t;have :=t.1.2;have :=t.2;omega) (by omega)
  have cap (z) (p:R z) : z<5*a+i:=by
    have :=p.1.2;unfold D at this;omega
  refine ⟨f.haveAt _ (by omega) (by omega),⟨one,by unfold D;omega⟩,?_⟩
  by_cases b:4≤i
  · refine Tide.Trail.loss (P:=R) (i:=i) (j:=j) s ⟨kept,by omega,q,top,cap,?_⟩
    rw [popEq (Q:=P)]
    · exact ev
    intro z l u;exact ⟨fun t=>t.1.1,fun t=>⟨⟨t,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine DuoPass.Y.odd (P:=R) s kept ((q 0 (by omega)).mpr (by omega))
    ((q 1 (by omega)).mpr (by omega)) (mt (q _ (by omega)).mp (by omega)) ?_
    ((top _ (by omega) (by omega)).mpr (by omega)) ⟨?_,?_,?_⟩ ?_
  · intro z h;have :=cap z h;by_cases g:4*a≤z
    · rw [top _ g (by omega)] at h;omega
    omega
  · intro z l u o;rw [Nat.add_assoc,q _ (by omega),q _ (by omega)];omega
  · intro z l u o;rw [Nat.add_assoc (3*a+k) z 1,Nat.add_assoc (3*a) k,Nat.add_assoc (3*a) k,
      q _ (by omega),q _ (by omega)];omega
  · intro z l u;exact (q _ (by omega)).mpr (by omega)
  rw [Narrow.holeCount _ (by omega : 4*a+k+3≤5*a) (by omega) (by omega : 4*a+k+3≤4*a+k+j)
      (by intro z l u;rw [top _ (by omega) (by omega)];omega)]
  split <;> omega
#print axioms pArc
end
end Screen.Coast
