import CoastPassSpindle
import CoastPassStrandLoss
import GapPassStitchPlay
import ZeroPassBend
import CoastPassIslandFinal
import CoastPassXOrd
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 2700000
set_option maxRecDepth 5000

open CrestPass

namespace Bridge
open Pivot
variable {v b : Nat}

structure Links (a n b:Nat) (P:Board) : Prop where
  gap:¬P (3*a+(n-2))
  last:P (3*a+(n-3)) ↔ P (3*a+(n-1))
  pairs:∀ j,b<j → j<n-3 → j%2=1 → (P (3*a+j) ↔ P (3*a+(j+1)))

def Link (n b x y:Nat):Prop :=
  b<x ∧ b<y ∧ x<n ∧ y<n ∧ x≠y ∧
  ((x=n-3 ∧ y=n-1) ∨ (y=n-3 ∧ x=n-1) ∨
  (x%2=1 ∧ x<n-3 ∧ y=x+1) ∨ (y%2=1 ∧ y<n-3 ∧ x=y+1))

theorem Links.mate (s:Bounds a c k n) (p:Links a n b P)
    (ub:b≤n-4) (e:b%2=0) (l:b<x) (u:x<n) (q:P (3*a+x)) :
    ∃ y, Link n b x y ∧ P (3*a+y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have g:x≠n-2:=fun h=>p.gap (h ▸ q)
  by_cases h:x=n-1
  · subst x
    exact ⟨_,by unfold Link;omega,p.last.mpr q⟩
  by_cases d:x=n-3
  · subst x;exact ⟨_,by unfold Link;omega,p.last.mp q⟩
  by_cases r:x%2=1
  · exact ⟨_,by unfold Link;omega,(p.pairs x l (by omega) r).mp q⟩
  refine ⟨x-1,by unfold Link;omega,(p.pairs (x-1) (by omega) (by omega) (by omega)).mpr ?_⟩
  rwa [show x-1+1=x by omega]

theorem Links.keep (s:Bounds a c k n) (p:Links a n b P)
    (z:Link n b x y) (eq:∀ j, b<j → j<n → (R (3*a+j) ↔ P (3*a+j) ∧ j≠x ∧ j≠y))
    (u:b≤n-4) : Links a n b R := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  unfold Link at z
  refine ⟨?_,?_,?_⟩
  · rw [eq _ (by omega) (by omega)];exact fun r=>p.gap r.1
  · rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega),p.last]
    exact and_congr_right fun _=>by omega
  intro j l r e
  rw [eq _ l (by omega),eq _ (by omega) (by omega),p.pairs j l r e]
  exact and_congr_right fun _=>by omega

structure Calm (a c k n:Nat) (P:Board) : Prop where
  f:Room a c (3*a) P
  first:∀ i,i≤2 → P (3*a+i)
  upper:∀ i,n≤i → i<a → P (3*a+i)
  cut:¬P (4*a)
  links:Links a n 2 P
  top:∀ z,P z → z<4*a+n
  xp:Strand.twinned n (4*a) P
  d:pop (CrestPass.hole a P) 1 (a+1)%2=0

structure Crest (a c k n b:Nat) (P:Board) : Prop where
  f:Room a c (3*a) P
  idx:2≤b ∧ b≤n-4 ∧ b%2=0
  first:∀ i,i<b → P (3*a+i)
  miss:¬P (3*a+b)
  links:Links a n b P
  upper:∀ i,n≤i → i<a → P (3*a+i)
  top:∀ z,4*a≤z → (P z ↔ (4*a<z ∧ z<4*a+b) ∨ z=4*a+k+n)
  odd:pop (CrestPass.hole a P) 1 (a+1)%2=1

end Bridge
end
end Screen.Coast.GapPass
