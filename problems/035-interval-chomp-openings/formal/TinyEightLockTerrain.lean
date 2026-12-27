import TinyEightLockCheck
namespace Interval.Eight.Locks
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 95000
variable {a g m n i j k l z x y t u v r e b s : Nat} {P Q:Board}
open Shelf Jet
variable {K N B H d w q : Nat}

def zone (a g:Nat) : Board := hole (a-(4*g-4)) (a-(2*g-5))

structure Fresh (a g:Nat) (P:Board) : Prop where
  lo:31≤a
  hg:g=3∨g=4
  hold:Frozen a 8 (field a g) (rest a g) (zone a g) P

def below (a g:Nat) (P:Board) := slide (rest a g) (zone a g) P
def west (a g i:Nat) (P:Board) := digits (below a g P) 0 (low g i)
def east (a g i:Nat) (P:Board) := digits (below a g P) (a-len g i) (len g i)
def top (a g i:Nat) (P:Board) := digits (below a g P) (a+high g i) (low g i-high g i)
def beginWith (a g i:Nat) (P:Board) :=
  plan g i (west a g i P) (east a g i P) (top a g i P)

theorem ran (k w i:Nat) : (2^w-2^k:Nat).testBit i ↔ k≤i ∧ i<w := by
  by_cases l:k≤w
  · have e:2^w-2^k=2^k*(2^(w-k)-1):=by rw [Nat.mul_sub,Nat.mul_one,←Nat.pow_add,show k+(w-k)=w by omega]
    rw [e,←Nat.add_zero (2^k*_),Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos _)]
    split
    · simp;omega
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq];omega
  have e:=Nat.pow_le_pow_right (n:=2) (by decide) (show w≤k by omega)
  rw [Nat.sub_eq_zero_of_le e];simp;omega

theorem wingBound (z:b<2^(len g i)) : wing g i b<2^7 := by
  let w:=7-len g i
  have l:len g i≤7:=by unfold len;omega
  have q:=Nat.mul_le_mul_left (2^w) (show b+1≤2^(len g i) by omega)
  rw [Nat.mul_add,Nat.mul_one,←Nat.pow_add,show w+len g i=7 by unfold w;omega] at q
  have:=Nat.two_pow_pos (low g i)
  have:=Nat.two_pow_pos w
  change 2^w*b+(2^w-2^(low g i))<2^7
  omega

theorem startBound (hg:g=3∨g=4) (i:Nat) : start g i<2^11 := by
  have q:=Nat.pow_le_pow_right (n:=2) (by decide) (show g+7≤11 by omega)
  have:=Nat.two_pow_pos i;unfold start;omega

namespace Fresh
variable (f:Fresh a g P)
include f

theorem fixed (l:x<g+7) : P x := by
  have:=f.lo;have:=f.hg;exact f.hold.1.2.1 _ (by unfold rest;omega) (.inl l)

theorem frozen (l:a-(4*g-4)≤x) (h:x<a-(2*g-5)) : P (rest a g+x) := by
  apply f.hold.2 _ (.inr (by omega))
  rintro ⟨i,p,e⟩;unfold zone hole at p;omega

theorem force (l:i<g+7) :
    ∃ t,t<2^(rem g i (top a g i P)) ∧
      west a g i P=fill (forced g i (top a g i P)) t := by
  let q:=top a g i P
  let k:=forced g i q
  have lo:=f.lo;have hg:=f.hg
  have w:q<2^(low g i-high g i):=width _ _ _
  have n:k≤low g i:=by
    unfold k forced
    split
    · omega
    rename_i z
    have:=(Nat.log2_lt z).mpr w
    unfold high at *;omega
  have e:∀ j,j<k → below a g P (0+j):=by
    intro j p
    unfold k forced at p
    split at p
    · omega
    rename_i z
    have r:=(Nat.log2_lt z).mpr w
    have t:=((digBit (below a g P) (a+high g i) r).mp (Nat.testBit_log2 z)).2
    have h:high g i≤low g i:=by unfold high;omega
    refine ⟨.inl (by unfold low at *;omega),f.hold.1.2.2 _ t _ (.inr (by omega)) ?_⟩
    unfold D;unfold low at *;omega
  refine ⟨_,width (below a g P) k (low g i-k),?_⟩
  exact fillRead (k:=k) (by omega) e (fun _ _=>by rw [Nat.zero_add])
end Fresh
end
end Interval.Eight.Locks
