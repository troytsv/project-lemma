import FanFifthRowsFork
import EdgeFifthShift
import DuoPassEnds
import DuoPassFinal
import CrestPassMidHigh
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
open Middle
namespace Ends
def Shear (a c k m : Nat) : Prop :=
  ∀ {i j P}, (i=m-1 ∨ i=m-2) → 2≤j → j<m → Room a c (4*a-1) P →
  (∀ z,4*a-1≤z → (P z ↔ z<5*a-1 ∧ z≠4*a-1 ∧ z≠4*a+2 ∧ z≠4*a+i ∧ z≠4*a+k+j)) →
  (Loss a c off P ↔ j=3)

def Late (a c k m : Nat) : Prop :=
  ∀ {P}, Room a c (4*a+1) P →
  (∀ z,4*a<z → (P z ↔ z≤5*a+1 ∧ z≠4*a+2 ∧ z≠4*a+3 ∧ z≠4*a+(m-1) ∧ z≠4*a+k+3)) →
  Loss a c off P

def Early (a c m : Nat) : Prop :=
  ∀ {P t},3≤t → t≤m-3 → Room a c (4*a+1) P →
  (∀ z,4*a<z → (P z ↔ (z≤5*a+1 ∧ z≠4*a+2 ∧ z≠4*a+t ∧ z≠4*a+(m-2) ∧ z≠5*a-1) ∨ z=6*a-2)) →
  Loss a c off P

structure Mount (a c m i : Nat) (P : Board) : Prop where
  e : i=m-1 ∨ i=m-2
  f : Room a c (4*a+1) P
  pts : ∀ z,4*a<z → z<6*a → (P z ↔ (z≤5*a+1 ∧ z≠4*a+2 ∧ z≠4*a+i) ∨ z=6*a+i-m)
  top : ∀ z,P z → z≤6*a+1

theorem puncture {l r j : Nat} (u:l≤j) (v:j<r) (q:∀ z,l≤z → z<r → (P z ↔ z≠j)) :
    pop P l r+1=r-l := by
  have t:=popDrop (P:=fun _=>True) (Q:=P) u v trivial
    (by intro z l r;rw [q z l r,true_and])
  rwa [popfull (P:=fun _=>True) (by intros;trivial)] at t

theorem after (s : Bounds a c k m) (f : Room a c (4*a+1) P)
    (l : 4*a<x) (u : 4*a<y) : Room a c (4*a+1) (duo a c P x y) :=
  ⟨(f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
    fun z l u=>⟨⟨f.haveAt _ l u,by unfold D;omega⟩,by unfold D;omega⟩⟩

namespace Mount
variable (s : Bounds a c k m) (h : Mount a c m i P)
include s h

theorem lens : Draw a c k m P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.e
  refine ⟨⟨⟨h.f,?_⟩,(h.pts _ (by omega) (by omega)).mpr (by omega),
    fun p=>by have :=(h.pts _ (by omega) (by omega)).mp p;omega,
    (h.pts _ (by omega) (by omega)).mpr (by omega)⟩,
    .inl ((h.pts _ (by omega) (by omega)).mpr (by omega)),?_⟩
  · intro z p l;by_cases b:z<6*a
    · have :=(h.pts _ (by omega) b).mp p;omega
    omega
  rw [popfull (by intro z l u;exact (h.pts _ (by omega) (by omega)).mpr (by omega))];omega

theorem dwell : Answer a c P (4*a) (6*a+i-m) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd;have :=h.e
  let R:=duo a c P (4*a) (6*a+i-m)
  have eq (z) (l:4*a+3≤z) (u:z<5*a) : R z ↔ z≠4*a+i := by
    unfold R duo cut D;rw [h.pts _ (by omega) (by omega)];omega
  refine ⟨h.f.haveAt _ (by omega) (by omega),
    ⟨(h.pts _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩
  refine oneLoss (P:=R) s.toSize s.e s.l s.w (FifthHigh.one s (leaves s))
    ⟨⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
      fun _ l u=>⟨⟨h.f.haveAt _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩,?_,?_,?_⟩
    (.inl ((eq _ (by omega) (by omega)).mpr (by omega)))
  · intro z p
    by_cases l : z≤4*a
    · omega
    have cap:=h.top _ p.1.1
    have r : z<6*a → (z≤5*a+1 ∧ z≠4*a+2 ∧ z≠4*a+i) ∨ z=6*a+i-m:=fun b=>(h.pts _ (by omega) b).mp p.1.1
    have :=p.1.2;have :=p.2;unfold D at *;omega
  · intro z u;unfold R duo cut D
    by_cases b:z=0
    · omega
    rw [h.pts _ (by omega) (by omega)];omega
  have :=puncture (j:=4*a+i) (by omega) (by omega) eq
  omega

theorem exits (x : Nat) (v : windows a m x) : ¬Loss a c off (clip (6*a) (cut a c P x)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  unfold windows at v
  rw [dropClip (by intro y p;have :=p.2;unfold D at this;omega)]
  intro t
  by_cases b:x=4*a
  · subst x;exact (h.dwell s).reject ⟨(h.dwell s).1,t⟩
  exact (h.lens s).front s (forkLaw s) x (by omega) ⟨h.f.haveAt _ (by omega) (by omega),t⟩

#print axioms exits
end Mount
end Ends
end
end Screen.DuoPass.FanFifth
