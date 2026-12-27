import CrestPassDawnDive
import ZeroPassClose2
import ZeroPassLift
import ZeroPassPaired
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
open FifthHigh
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000


def Sync (a c k m : Nat) : Prop :=
  ∀ {P}, ZeroRead.Layer a c k m P → ¬P (3*a+1) → ¬P (3*a+2) →
    (P (4*a) ↔ P (3*a+(k+m))) → Loss a c off P

structure Mesh (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q0 : P (3*a)
  q1 : P (3*a+1)
  q2 : ¬P (3*a+2)
  x1 : P (4*a+1)
  cap : ∀ z, P z → 4*a+1<z → 4*a+k<z ∧ z<5*a
  a0 : P (4*a)
  hm : P (3*a+(k+m))
  odd : ys a k P%2=1

theorem Mesh.link (s : Bounds a c k m) (h : Mesh a c k m P) (p : P x)
    (e : 3*a+i+a≤x) (r : x+c≤3*a+i+2*a) : P (3*a+i) := by
  obtain ⟨d,t⟩:=(Gap.physicalD s.region).mp (show D a c (3*a+i) x by unfold D;omega)
  exact h.f.ok.2 _ p _ (fullAfter s.region (by omega : 2*a≤3*a) i) d t

theorem Mesh.mid (s : Bounds a c k m) (h : Mesh a c k m P) : Mid a k m P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have w:=h.odd;unfold ys at w
  obtain ⟨x,l,u,p⟩:=popPoint (P:=P) (l:=4*a+k+1) (r:=5*a) (by omega)
  intro j a' b
  exact h.link s p (by omega) (by omega)

theorem Mesh.go (s : Bounds a c k m) (h : Mesh a c k m P)
    (l : 2≤i) (u : i<k+m) (o : ys a k (cut a c P (3*a+i))%2=1) :
    Mesh a c k m (cut a c P (3*a+i)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  exact ⟨⟨h.f.toReady.keep s.toSize (by omega),fun t j g=>⟨h.f.haveAt t j g,by unfold D;omega⟩⟩,
    ⟨h.q0,by unfold D;omega⟩,⟨h.q1,by unfold D;omega⟩,fun p=>h.q2 p.1,⟨h.x1,by unfold D;omega⟩,
    fun _ p l=>h.cap _ p.1 l,⟨h.a0,by unfold D;omega⟩,⟨h.hm,by unfold D;omega⟩,o⟩

theorem Mesh.remove (s : Bounds a c k m) (h : Mesh a c k m P) :
    Rail a c k (cut a c P (4*a)) ∧ hs a (cut a c P (4*a))=hs a P+1 ∧
    ys a k (cut a c P (4*a))%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine ⟨⟨⟨h.f.toReady.keep s.toSize (by omega),fun t j g=>⟨h.f.haveAt t j g,by unfold D;omega⟩⟩,
    ⟨h.q0,by unfold D;omega⟩,⟨h.q1,by unfold D;omega⟩,⟨h.x1,by unfold D;omega⟩,?_⟩,
    (Narrow.toggle (by omega) (by omega) h.a0 c).symm,?_⟩
  · intro x p l
    by_cases g:4*a+1<x
    · exact .inr (h.cap _ p.1 g)
    have :=p.2;unfold D at this;omega
  unfold ys
  rw [popEq (Q:=P) (by intro x j u;exact and_iff_left (by unfold D;omega))]
  exact h.odd

theorem Mesh.exit (s : Bounds a c k m) (h : Mesh a c k m P)
    (d : hs a P%2=1) : ¬goodAt a c off P (4*a) := by
  obtain ⟨r,z,e⟩:=h.remove s
  obtain ⟨j,p,b⟩:=Dawn.bounce s r (by omega) e (fun p=>h.q2 p.1)
  rintro ⟨_,l⟩
  refine (Interval.recursion.mp l).2 ⟨_,p,?_⟩
  rcases b with b|⟨b,b'|b'⟩
  · exact b
  · exact Dawn.bright s (evenTop s) (closeBoth s).1 b b'
  exact b.loss s (evenTop s) (closeBoth s).1 b'

#print axioms Mesh.exit
end
end Screen.DuoPass.Middle
