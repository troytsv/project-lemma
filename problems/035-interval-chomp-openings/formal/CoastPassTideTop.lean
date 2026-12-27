import CoastPassTideEven
import ZeroPassLift
import GapPassGap
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Tide
open Narrow

variable (s:Bounds a c k n) (p:Trail a c k n i j P)
include s p
theorem Trail.tower (l:i+1<t) (u:t≤n) (e:t%2=0) (q:t≤j) :
    Answer a c P (3*a+(k+t)) (3*a+(k+t+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let R:=duo a c P (3*a+(k+t)) (3*a+(k+t+1))
  have eq (z) (u:z≤a) : R (3*a+z) ↔ z≠i ∧ z≠k+t ∧ z≠k+t+1 :=by
    unfold R duo cut D;rw [p.q _ u];omega
  have up (z) (l:4*a<z) : R z ↔ z<4*a+i ∨ 4*a+k+i<z ∧ z<4*a+k+t:=by
    by_cases c':z<5*a+2
    · unfold R duo cut D;rw [p.top _ (by omega) c'];omega
    exact iff_of_false (fun h=>by have :=p.cap _ h.1.1;have :=h.1.2;unfold D at this;omega) (by omega)
  have x:=(p.q (k+t) (by omega)).mpr (by omega)
  have y:cut a c P (3*a+(k+t)) (3*a+(k+t+1)) :=
    ⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩
  refine ⟨x,y,GapPass.tower (P:=R) (b:=i) s (fun {_}=>DuoPass.FifthHigh.paired s)
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),by omega,
    (eq 0 (by omega)).mpr (by omega),(eq 1 (by omega)).mpr (by omega),
    fun _=>⟨(eq _ (by omega)).mpr (by omega),(eq _ (by omega)).mpr (by omega)⟩,
    mt (eq i (by omega)).mp (by omega),?_,fun z l u=>(up _ l).mpr (.inl u),?_,?_,?_⟩⟩
  · rw [show 4*a=3*a+a by omega,Nat.add_assoc (3*a) k n,eq _ (by omega),eq _ (by omega)];omega
  · intro z l h;rw [up _ l] at h;omega
  · unfold DuoPass.FifthHigh.hs R duo
    rw [←toggle (by omega) (by omega) y c,←toggle (by omega) (by omega) x c,Trail.debt s p]
  unfold DuoPass.FifthHigh.ys
  rw [Tandem.stripCount R (by omega:4*a+k+1≤4*a+k+i+1) (by omega:4*a+k+i+1≤4*a+k+t)
    (by omega) (by intro z l u;rw [up _ (by omega)];omega)];omega

theorem Trail.cliff (l:i+1<t) (u:t≤n) (e:t%2=1 ∨ j=n-1 ∧ t=n) :
    Answer a c P (3*a+(k+t)) (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let R:=duo a c P (3*a+(k+t)) (4*a+1)
  have eq (z) (u:z≤a) : R (3*a+z) ↔ z≠i ∧ z≠k+t :=by
    unfold R duo cut D;rw [p.q _ u];omega
  have up (z) (l:4*a<z) : R z ↔ 4*a+2≤z ∧ z<4*a+i ∨ 4*a+k+i<z ∧ z<4*a+k+min t j:=by
    by_cases c':z<5*a+2
    · unfold R duo cut D;rw [p.top _ (by omega) c'];omega
    exact iff_of_false (fun h=>by have :=p.cap _ h.1.1;have :=h.2;unfold D at this;omega) (by omega)
  have x:=(p.q (k+t) (by omega)).mpr (by omega)
  refine ⟨x,⟨(p.top _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,
    bothFree (P:=R) s (DuoPass.FifthHigh.pureY s)
      (CrestPass.kept s.toSize p.f (by omega) (by omega))
      ((eq 0 (by omega)).mpr (by omega)) ((eq 1 (by omega)).mpr (by omega)) ?_ ?_ ?_
      (oddPlus (by omega) (by omega) x (by omega) (by rw [Trail.debt s p]) c)
      (fun z l u=>(eq z (by omega)).mpr (by omega))
      ⟨i,by omega,by omega,mt (eq _ (by omega)).mp (by omega)⟩⟩
  · intro z h;by_cases d:z≤4*a
    · exact .inl d
    rw [up _ (by omega)] at h;omega
  · rw [Tandem.stripCount R (by omega:4*a+2≤4*a+2) (by omega:4*a+2≤4*a+i)
      (by omega) (by intro z l u;rw [up _ (by omega)];omega)];omega
  rw [Tandem.stripCount R (by omega:4*a+k+1≤4*a+k+i+1) (by omega:4*a+k+i+1≤4*a+k+min t j)
    (by omega) (by intro z l u;rw [up _ (by omega)];omega)];omega

theorem Trail.stitch (h:j=n-1) :
    Answer a c P (3*a+(n-1)) (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let R:=duo a c P (3*a+(n-1)) (4*a)
  have eq (z) (u:z<a) : R (3*a+z) ↔ z≠i ∧ z≠n-1 :=by
    unfold R duo cut D;rw [p.q _ (by omega)];omega
  have x:=(p.q (n-1) (by omega)).mpr (by omega)
  have y:cut a c P (3*a+(n-1)) (4*a):=
    ⟨(p.top _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩
  refine ⟨x,y,GapPass.Pivot.Edge.loss (P:=R) (b:=i) (v:=i) s
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),by omega,⟨mt (eq _ (by omega)).mp (by omega),?_,?_⟩,
      fun z u=>(eq z (by omega)).mpr (by omega),mt (eq _ (by omega)).mp (by omega),
      mt (eq _ (by omega)).mp (by omega),fun z l u=>(eq _ u).mpr (by omega),?_,?_⟩⟩
  · intro z l u o;rw [eq _ (by omega),eq _ (by omega)];omega
  · intro z l u o;rw [eq _ (by omega),eq _ (by omega)];omega
  · intro z q
    by_cases c':z<5*a+2
    · unfold R duo cut D;rw [p.top _ (by omega) c'];omega
    exact iff_of_false (fun h=>by have :=p.cap _ h.1.1;have :=h.2;unfold D at this;omega) (by omega)
  unfold R duo
  rw [←toggle (by omega) (by omega) y c,←toggle (by omega) (by omega) x c,Trail.debt s p]

#print axioms Trail.tower
#print axioms Trail.cliff
#print axioms Trail.stitch
end Tide
end
end Screen.Coast
