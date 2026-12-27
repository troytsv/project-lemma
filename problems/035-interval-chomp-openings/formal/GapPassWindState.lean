import GapPassWindGrow
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

open CrestPass

open DuoPass.FifthHigh
namespace Wind
variable {h v b d : Nat}

structure State (a c k n h r:Nat) (P:Board) : Prop where
  f : Ready a c P
  idx : 1≤h ∧ h≤r ∧ r<n ∧ r%2=1 ∧ (h%2=1 ∨ h=2)
  row : ∀ z, 2*a≤z → z<3*a → (P z ↔ z≤2*a+k+r)
  low : ∀ j, j≤k → (P (3*a+j) ↔ j≠1 ∧ j≠3)
  high : ∀ j,1≤j → j≤h → (P (3*a+k+j) ↔ j<h)
  upper : ∀ j,r<j → j≤n → ¬P (3*a+k+j)
  blend : 5≤h → ∀ j,h<j → j≤r → j%2=1 → (P (3*a+k+j) ↔ P (3*a+k+(j-1)))
  tiny : h≤3 → (r=n-1 ∧ ∀ j,h<j → j≤r → P (3*a+k+j))
  cap : ∀ z,P z → 4*a≤z → 4*a+k+4≤z ∧ z<4*a+k+h
  parity : ys a k P%2=0

/-- Source columns after the two moves that clear the surviving Y entries. -/
structure Sample (a c k n:Nat) (P R:Board) (cutQ:Bool) (u x y z:Nat) : Prop where
  f : Ready a c R
  cap : ∀ j,R j → j<4*a
  d : ∀ j,j≤k → (R (2*a+j) ↔ cutQ=false ∨ j≠2)
  q : ∀ j,j≤k → (R (3*a+j) ↔ cutQ=false ∧ j≠1 ∧ j≠3 ∧ j≠x ∧ j≠y)
  ncol : ∀ j,1≤j → j≤n → (R (2*a+k+j) ↔ j≤u)
  hcol : ∀ j,1≤j → j≤n → (R (3*a+k+j) ↔ P (3*a+k+j) ∧ j≠z ∧ (cutQ=false ∨ 2<j))

variable {u:Nat} {g:Bool} {L:Stage}
theorem Sample.good (s:Bounds a c k n) (h:Sample a c k n P R g u x y z)
    (bx:1≤x) (by':1≤y) (ex:x≤n) (ey:y≤n) (d:dark L=g)
    (start:(L,0)∈starts) (path:Trace (joint a k R) L (n-1))
    (top:joint a k R n=if g then lastN else thin) : Loss a c off R:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have tip:Profile.tip a R=tipFor L:=by
    unfold tipFor;rw [d];cases g <;>
      simp only [Profile.tip,noQ,right,Tip.mk.injEq,onB,offB,ite_true,Bool.false_eq_true,ite_false]
    · exact ⟨(h.d 0 (by omega)).mpr (by omega),
        (h.q 0 (by omega)).mpr ⟨rfl,by omega⟩,fun p=>Nat.lt_irrefl _ (h.cap _ p)⟩
    exact ⟨(h.d 0 (by omega)).mpr (by omega),fun p=>(by decide : true≠false) ((h.q 0 (by omega)).mp p).1,
      fun p=>Nat.lt_irrefl _ (h.cap _ p)⟩
  let s0:=if g then lit else Profile.both
  have edge:UpperShelf.Edge a k n R s0 s0 s0:=by
    intro j l r;rw [ite_self,ite_self]
    have dj : R (2*a+j):=(h.d j r).mpr (.inr (by omega))
    unfold s0;cases g
    · exact slotBoth.mpr ⟨(h.q _ r).mpr ⟨rfl,by omega⟩,dj⟩
    exact slotLit.mpr ⟨fun p=>(by decide : true≠false) ((h.q _ r).mp p).1,dj⟩
  obtain ⟨m,v⟩:∃ m,3+2*m+3=n:=⟨(n-6)/2,by omega⟩
  have v':=beginWalk (m:=m) (F:=joint a k R)
    (by rw [show 3+2*m+2=n-1 by omega];exact path) start (by rw [v,d];exact top)
  rw [d] at v'
  exact (UpperShelf.transfer s h.f h.cap tip edge (s':=if g then 3 else 12)
    (d:=if g then 6 else 7) (by unfold s0;cases g <;> decide +kernel)
    (by unfold s0;cases g <;> decide +kernel) (by unfold s0;cases g <;> decide +kernel) v).mpr v'

#print axioms Sample.good
end Wind
end
end Screen.Coast.GapPass
