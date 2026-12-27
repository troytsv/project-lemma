import DuoPassNestWave
import CrestPassDawnShift
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle

open FifthHigh Narrow

namespace Nest


def Match (b i : Nat) (P:Board) := ∀ j,2≤j→j<i→j%2=0→(P (b+j) ↔ P (b+j+1))

def Form (a k m i : Nat) (P:Board) :=
    (ys a k P%2=0 ∧ ∃ b, i≤b ∧ b≠i+1 ∧ b≤k+i+1 ∧ (b=i→i<m-2) ∧
       ∀ j,i≤j → j<a → (P (3*a+j) ↔ j≠i+1 ∧ j≠b)) ∨
    (ys a k P%2=1 ∧ (¬P (3*a+(k+m)) ∨
       ∃ r, i+4≤r ∧ r<m ∧ r%2=0 ∧ ∀ j,i≤j→j<a→(P (3*a+j) ↔ j≠i+1 ∧ j≠k+r)))

structure Loom (a c k m i : Nat) (P:Board) : Prop where
  f:Room a c (3*a) P
  il:4≤i
  iu:i+2≤m
  ie:i%2=0
  q0:P (3*a)
  q1:P (3*a+1)
  gap:¬P (3*a+(i+1))
  tip:P (4*a+1)
  cap:∀ z,P z → z<4*a ∨ 4*a<z ∧ z<4*a+i ∨ 4*a+k+(i+1)<z ∧ z<5*a
  par:hs a P%2=1
  xp:Match (4*a) i P
  qp:Match (3*a) i P
  v:Form a k m i P

def ShadeLaw (a c k m:Nat) := ∀ {P:Board} {i r:Nat},Room a c (3*a) P → 4≤i → i%2=0 →
  i+4≤r → r<m → r%2=0 → P (3*a) → ¬P (3*a+1) → Match (3*a) i P →
  (∀ j,i≤j→j<a→(P (3*a+j) ↔ j≠i+1 ∧ j≠k+r)) →
  (∀ z,P z→4*a≤z→4*a+k+(i+1)<z ∧ z<4*a+k+r) →
  hs a P%2=0 → ys a k P%2=0 → Loss a c off P

theorem Match.mate (h : Match b i P) (l : b+2≤x) (u:x<b+i) (p:P x) (e:i%2=0) :
    ∃ y,b+2≤y ∧ y<b+i ∧ P y ∧ ((x-b)%2=0 ∧ y=x+1 ∨ (y-b)%2=0 ∧ x=y+1) := by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : b≤x)
  by_cases g:r%2=0
  · exact ⟨b+r+1,by omega,by omega,(h _ (by omega) (by omega) g).mp p,.inl (by omega)⟩
  exact ⟨b+(r-1),by omega,by omega,(h _ (by omega) (by omega) (by omega)).mpr
    (by rwa [show b+(r-1)+1=b+r by omega]),.inr (by omega)⟩

theorem Match.parity (h : Match b i P) (l:2≤i) (e:i%2=0) : pop P (b+2) (b+i)%2=0 := by
  rw [show b+i=b+2+2*((i-2)/2) by omega]
  apply Y.pairedCount
  intro j u;rw [Nat.add_assoc b 2];exact h _ (by omega) (by omega) (by omega)

namespace Loom
variable (s:Bounds a c k m) (h:Loom a c k m i P)
include s h

theorem middle (y:P x) (l:4*a+k<x) (u:x<5*a) : Mid a k m P := by
  intro j b t;have :=s.sum;have :=s.offset
  exact Islands.down s h.f y (by omega) (by unfold D;omega)

theorem stock : ∃ b, ∀ j,m<j→j≤k→j≠b→P (3*a+j) := by
  rcases h.v with ⟨_,b,_,_,_,_,q⟩|⟨w,_⟩
  · have :=s.sum;have :=s.offset;have :=h.iu
    exact ⟨b,fun _ l u d=>(q _ (by omega) (by omega)).mpr (by omega)⟩
  unfold ys at w
  obtain ⟨y,l,u,p⟩:=popPoint (show pop P (4*a+k+1) (5*a)≠0 by omega)
  exact ⟨0,fun _ b t _=>h.middle s p (by omega) u _ b t⟩

theorem low (l:x≤3*a) : ¬goodAt a c off P x := by
  have :=s.w;have :=s.l
  obtain ⟨b,q⟩:=h.stock s
  by_cases u:b=k-1
  · exact Narrow.Shift.allLow s h.f h.q0 h.q1 (q _ (by omega) (by omega) (by omega)) _ l
  exact Narrow.allLow s h.f h.q0 h.q1 (q _ (by omega) (by omega) (by omega)) _ l

theorem lower (b:ys a k P%2=0) : ¬goodAt a c off P (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e
  have :=h.iu;have :=h.ie
  obtain ⟨_,j,l,d,u,g,t⟩:=h.v.resolve_right (by rintro ⟨e,_⟩;omega)
  let R:=cut a c P (3*a+1)
  have r:Room a c (3*a) R:=⟨h.f.toReady.keep s.toSize (by omega),
    fun _ l u=>⟨h.f.haveAt _ l u,by unfold D;omega⟩⟩
  have zero:R (3*a):=⟨h.q0,by unfold D;omega⟩
  have one:¬R (3*a+1):= fun p=>p.2 (.inl rfl)
  have line:Line a i j R:=by
    refine ⟨fun z b u e=>?_,fun z l u=>?_⟩
    · unfold R cut;rw [h.qp z b u e];exact and_congr_right fun _=>by unfold D;omega
    unfold R cut;rw [t _ l u,and_iff_left (by have :=h.il;unfold D;omega)]
  have cap (x) (p:R x) (v:4*a≤x) : 4*a+k+(i+1)<x ∧ x<5*a:=by
    have :=h.cap x p.1;have :=p.2;unfold D at this;omega
  rintro ⟨_,z⟩
  by_cases e:j≤m-2 ∨ i=m-2
  · have g₀:i=m-2 → j≠i:=fun v w=>by have :=g w;omega
    exact (Interval.recursion.mp z).2 ⟨_,down s r zero one h.il h.ie l d h.iu (by omega) line
      ((line.2 _ (by omega) (by omega)).mpr (by omega)) (fun _ p v=>by have :=cap _ p v;omega)⟩
  refine late s r zero ?_ one h.il h.ie (by omega) (by omega) u line z
  intro x p;apply Nat.lt_of_not_ge;intro y
  have aux (z) (q:P z) (v:4*a+k+(i+1)<z) (w:z<5*a) : z=5*a-1 := by
    apply Classical.byContradiction;intro m₁
    have :=h.il;have :=(t j l (by omega)).mp (Islands.down s h.f q (by omega) (by unfold D;omega))
    omega
  obtain ⟨a₁,a₂⟩:=cap x p y
  obtain ⟨v,q₁,q₂,q₃,q₄⟩:=popOther (by omega:4*a+k+1≤x) a₂ p.1 b
  exact q₄ ((aux _ q₃ (by have :=h.cap _ q₃;omega) q₂).trans (aux _ p.1 (by omega) a₂).symm)
end Loom
#print axioms Loom.lower
end Nest
end
end Screen.DuoPass.Film
