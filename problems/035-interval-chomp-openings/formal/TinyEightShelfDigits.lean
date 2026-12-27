import TinyEightShelfSpec
namespace Interval.Eight.Shelf
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 95000
variable {a g m n i j k l z x y t u v r e b s : Nat} {P Q:Board}
open Jet

theorem slice (h:k+j≤n) (e:y=x+k) :
    digits P y j=digits P x n / 2^k % 2^j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  by_cases t:i<j
  · apply Bool.eq_iff_iff.mpr
    rw [digBit _ _ t,decide_eq_true t,Bool.true_and,digBit _ _ (by omega),show y+i=x+(i+k) by omega]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp [t]

theorem fillRead (l:n=k+j) (h:∀ i,i<k→P (x+i)) (r:∀ i,i<j→(Q (y+i)↔P (x+k+i))) :
    digits P x n=fill k (digits Q y j) := by
  have t:2^k-1<2^k:=by have:=Nat.two_pow_pos k;omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [fill,Nat.testBit_two_pow_mul_add _ t]
  split
  · rename_i u
    exact Bool.eq_iff_iff.mpr (iff_of_true ((digBit _ _ (by omega)).mpr (h _ u)) (by simp [u]))
  by_cases d:i<n
  · apply Bool.eq_iff_iff.mpr
    rw [digBit _ _ d,digBit _ _ (by omega),r _ (by omega),show x+k+(i-k)=x+i by omega]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width _ _ _) (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]

def left (a:Nat) (P:Board) := digits P (2*a-7) 14
def right (a:Nat) (P:Board) := digits P (3*a-7) 12
def peak (a:Nat) (P:Board) := digits P (4*a-17) 13

namespace BoardAt
variable (d:BoardAt a g P)
include d
theorem render :
    pressure g (left a P) (right a P) (peak a P) =
    scan g (digits (slide (base a g) (field a g) P) 0 (g+7))
      (digits (slide (base a g) (field a g) P) (rest a g) (2*g+2))
      (digits (slide (base a g) (field a g) P) (2*a+g-17) 13) := by
  have:=d.lo;have:=d.mode
  unfold scan left right peak
  congr 1
  · apply fillRead (by omega)
    · exact fun i u=>d.full _ (by omega)
    intro i l
    rw [slide,and_iff_right (show field a g (0+i) from .inl (by omega))]
    rw [show base a g+(0+i)=2*a-7+(7-g)+i by unfold base;omega]
  · apply fillRead (by unfold depth;omega)
    · intro i u
      unfold depth at u
      rw [show 3*a-7+i=2*a+(a-7+i) by omega]
      exact d.high _ (by omega) (by omega)
    intro i l
    rw [slide,and_iff_right (show field a g (rest a g+i) from .inr (by omega))]
    rw [show base a g+(rest a g+i)=3*a-7+depth g+i by unfold base rest depth;omega]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h:i<13
  · apply Bool.eq_iff_iff.mpr
    rw [digBit _ _ h,digBit _ _ h,slide,and_iff_right (show field a g (2*a+g-17+i) from
      .inr (by unfold rest;omega))]
    rw [show base a g+(2*a+g-17+i)=4*a-17+i by unfold base;omega]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width _ _ _) (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]

omit d in theorem firstBit (l:y<6) :
    Frost.fire a g P y ↔ first g (left a P) y := by
  rw [Frost.fire,slice (n:=14) (k:=y) (by omega) (rfl:2*a-7+y=2*a-7+y)]
  exact Iff.rfl

theorem nextBit (y:Nat) :
    rear a P y ↔ next (left a P) y := by
  have:=d.lo
  rw [rear,slice (n:=14) (k:=6) (by decide) (show 2*a-1=2*a-7+6 by omega)]
  exact Iff.rfl

theorem lastBit : g=4 ∧ lastGate a P ↔ last g (left a P) (right a P) := by
  have:=d.lo;have:=d.mode
  have z:P (3*a-8):=by
    rw [show 3*a-8=2*a+(a-8) by omega]
    exact d.high _ (by omega) (by omega)
  have e:digits P (3*a-8) 7=2*(right a P%64)+1:=by
    have h:digits P (3*a-8) 7=fill 1 (digits P (3*a-7) 6):=
      fillRead (by decide) (fun i l=>by rwa [show 3*a-8+i=3*a-8 by omega])
        (fun i _=>by rw [show 3*a-8+1+i=3*a-7+i by omega])
    rw [h,slice (x:=3*a-7) (n:=12) (k:=0) (by decide) (rfl:3*a-7=3*a-7+0)]
    unfold fill right;rw [Nat.pow_zero,Nat.div_one] <;> rfl
  rw [lastGate,slice (x:=2*a-7) (n:=14) (k:=0) (by decide) (rfl:2*a-7=2*a-7+0),e]
  simp [last,left,Nat.pow_zero,Nat.div_one]
end BoardAt
end
end Interval.Eight.Shelf
