import CoastPassWeavePlay
import GapPassSingle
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

theorem Trail.beach (l:2≤t) (u:t+2≤n) (e:t%2=0) (w:t≠i) (d:max i t+1≠j) :
    Answer a c P (3*a+t) (3*a+(k+max i t+2)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let R:=duo a c P (3*a+t) (3*a+(k+max i t+2))
  refine ⟨(p.q _ (by omega)).mpr w,⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    GapPass.singleton (P:=R) (g:=min i t) (r:=max i t) s (CrestPass.kept s.toSize p.f (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_⟩
  · intro z h;unfold R duo cut D;rw [p.q _ h];omega
  intro z b
  by_cases c':4*a+z<5*a+2
  · unfold R duo cut D;rw [p.top _ (by omega) c'];omega
  apply iff_of_false _ (by omega)
  intro h;have :=p.cap _ h.1.1;have :=h.2;unfold D at this;omega

theorem Trail.shallow (h:i=n-2) (d:j=n-1) :
    Answer a c P (3*a+2) (3*a+(n-1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  let R:=duo a c P (3*a+2) (3*a+(n-1))
  have eq (z) (u:z≤a) : R (3*a+z) ↔ z≠2 ∧ z≠i ∧ z≠n-1 := by
    unfold R duo cut D;rw [p.q _ u];omega
  have q:=(p.q 2 (by omega)).mpr (by omega)
  have y:cut a c P (3*a+2) (3*a+(n-1)):=⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩
  refine ⟨q,y,GapPass.Pivot.Pre.loss (P:=R) (b:=2) (v:=2) s
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),by omega,
      ⟨mt (eq 2 (by omega)).mp (by omega),by intros;omega,?_⟩,
      (eq _ (by omega)).mpr (by omega),mt (eq _ (by omega)).mp (by omega),
      by rw [show 4*a=3*a+a by omega];exact (eq _ (by omega)).mpr (by omega),
      fun z u=>(eq _ (by omega)).mpr (by omega),mt (eq _ (by omega)).mp (by omega),
      mt (eq _ (by omega)).mp (by omega),fun z l u=>(eq _ (by omega)).mpr (by omega),?_,?_⟩⟩
  · intro z l u e;rw [eq _ (by omega),eq _ (by omega)];omega
  · intro z w
    by_cases c':z<5*a+2
    · unfold R duo cut D;rw [p.top _ (by omega) c'];omega
    exact iff_of_false (fun h=>h.1.2 (.inr (.inr (by omega)))) (by omega)
  unfold R duo;rw [←toggle (by omega) (by omega) y c,←toggle (by omega) (by omega) q c,Trail.debt s p]

theorem Trail.deep (l:4≤t) (u:t+2≤n) (e:t%2=0) (w:t≠i) (d:max i t+1=j) :
    Answer a c P (3*a+t) (3*a+2) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have ne : max i t=n-2 := by omega
  let R:=duo a c P (3*a+t) (3*a+2)
  have eq (z) (u:z≤a) : R (3*a+z) ↔ z≠2 ∧ z≠i ∧ z≠t := by
    unfold R duo cut D;rw [p.q _ u];omega
  have q:=(p.q t (by omega)).mpr (by omega)
  have y:cut a c P (3*a+t) (3*a+2):=⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩
  refine ⟨q,y,Strand.Weave.loss (P:=R) (v:=min i t) s
    ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),by omega,(eq 0 (by omega)).mpr (by omega),
    (eq _ (by omega)).mpr (by omega),mt (eq _ (by omega)).mp (by omega),
    mt (eq _ (by omega)).mp (by omega),mt (eq _ (by omega)).mp (by omega),
    fun z l u=>(eq _ (by omega)).mpr (by omega),?_,?_,?_⟩⟩
  · intro x y e
    have := Strand.limits (by omega) s.l (by omega) e
    rw [eq _ (by omega),eq _ (by omega)]
    rcases e with m|m|m <;> omega
  · intro z w
    by_cases c':z<5*a+2
    · unfold R duo cut D;rw [p.top _ (by omega) c'];omega
    exact iff_of_false (fun h=>h.2 (.inr (.inr (by omega)))) (by omega)
  unfold R duo;rw [←toggle (by omega) (by omega) y c,←toggle (by omega) (by omega) q c,Trail.debt s p]

#print axioms Trail.beach
#print axioms Trail.shallow
#print axioms Trail.deep
end Tide
end
end Screen.Coast
