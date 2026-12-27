import CoastPassFootHigh
import GapPassArcPlay
import GapPassBPosPlay
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Bay
open Narrow Shore Screen.DuoPass

theorem twoHoles {l u:Nat} (v:l≤x) (w:x<y) (t:y<u)
    (b:∀ z,l≤z → z<u → (P z ↔ z≠x ∧ z≠y)) : pop P l u + 2 = u-l := by
  have q:=popDrop (P:=fun z=>z≠y) (Q:=P) v (by omega:x<u) (by omega)
    (by intro z l u;rw [b _ l u,and_comm])
  have p:=popDrop (P:=fun _=>True) (Q:=fun z=>z≠y) (by omega:l≤y) t trivial
    (by intro _ _ _;simp)
  rw [popfull (P:=fun _=>True) (by intros;trivial)] at p
  omega

theorem threeHoles {l u:Nat} (v:l≤x) (w:x<y) (t:y<z) (g:z<u)
    (b:∀ m,l≤m → m<u → (P m ↔ m≠x ∧ m≠y ∧ m≠z)) : pop P l u + 3 = u-l := by
  have q:=popDrop (P:=fun m=>m≠y ∧ m≠z) (Q:=P) v (by omega:x<u) (by omega)
    (by intro z l u;rw [b _ l u,and_comm])
  have p:=twoHoles (P:=fun m=>m≠y ∧ m≠z) (by omega:l≤y) t g (by intros;rfl)
  omega

structure Pocket (a c k n i j r:Nat) (P:Board) : Prop where
  f:Room a c (4*a+1) P
  idx:2≤i ∧ i≤n-2 ∧ (j=n-1 ∨ j=n)
  gap:(i%2=0 ∧ (n+1≤r ∧ r≤k+2 ∨ i=n-2 ∧ k+3≤r ∧ r≤k+i)) ∨
      (i%2=1 ∧ j=n ∧ k+i≤r ∧ r≤k+i+1)
  top:∀ z,4*a<z → z≤5*a → (P z ↔ z<5*a ∧ z≠4*a+i ∧ z≠4*a+r ∧ z≠4*a+k+j)
  cap:∀ z,P z → z<5*a+i
  b:i%2=0 → ∀ z,5*a<z → z<5*a+i → P z
  par:i%2=1 → pop P (5*a+1) (5*a+i)%2=0

variable (s : Bounds a c k n) (h : Pocket a c k n i j r P)
include s h

theorem Pocket.foot : Foot a c k n P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx;have :=h.gap
  refine ⟨h.f,fun _ p=>by have :=h.cap _ p;omega,(h.top _ (by omega) (by omega)).mpr (by omega),?_,?_,?_⟩
  · by_cases g:i=2
    · exact .inr ⟨(h.top _ (by omega) (by omega)).mpr (by omega),
        (h.top _ (by omega) (by omega)).mpr (by omega)⟩
    exact .inl ((h.top _ (by omega) (by omega)).mpr (by omega))
  · rw [h.top _ (by omega) (by omega),h.top _ (by omega) (by omega)];omega
  rw [grow _ (by omega),bit0 (by rw [h.top _ (by omega) (by omega)];omega)]
  have :=threeHoles (P:=P) (by omega:4*a+1≤4*a+i) (by omega:4*a+i<4*a+r)
    (by omega:4*a+r<4*a+k+j) (by omega:4*a+k+j<5*a)
    (by intro z l u;rw [h.top _ (by omega) (by omega)];omega)
  omega

theorem Pocket.origin (l:4*a+2≤x) (u:x<5*a) (p:P x)
    (e:i=2 ∨ x=4*a+2) : Answer a c P (4*a) x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx;have :=h.gap
  refine (h.foot s).root s l u p (by rw [h.top _ (by omega) (by omega)];omega)
    (fun t=>by have :=h.cap _ t;omega) (fun g=>by have :=(h.top _ (by omega) (by omega)).mp g;omega) ?_
  by_cases g:r=k+3
  · have :=twoHoles (P:=P) (by omega:4*a+k+3≤4*a+r) (by omega:4*a+r<4*a+k+j)
      (by omega:4*a+k+j<5*a) (by intro z l u;rw [h.top _ (by omega) (by omega)];omega)
    exact .inr (.inl (by omega))
  by_cases q:x=4*a+k+3
  · right;right
    have t:=holeCount P (L:=4*a+k+4) (R:=5*a) (t:=5*a) (i:=4*a+k+j)
      (by omega) (by omega) (by omega) (by intro z l u;rw [h.top _ (by omega) (by omega)];omega)
    split at t <;> omega
  exact .inl ⟨(h.top _ (by omega) (by omega)).mpr (by omega),q⟩
#print axioms Pocket.foot
#print axioms Pocket.origin
end Bay
end
end Screen.Coast
