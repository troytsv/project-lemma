import EightQuietVState
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}

theorem chunk (l:i+j≤s) (h:u=Jet.digits P a s) :
    Jet.digits P (a+i) j=(u/2^i)%2^j := by
  apply Nat.eq_of_testBit_eq
  intro d
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_div_two_pow,h]
  by_cases t:d<j
  · rw [and_iff_right t,Jet.digBit _ _ t,Jet.digBit _ _ (by omega),show a+(d+i)=a+i+d by omega]
  rw [Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (Jet.width _ _ j) (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp [t]

theorem trunc (l:j≤s) (h:u=Jet.digits P a s) :
    Jet.digits P a j=u%2^j := by
  simpa using chunk (i:=0) (j:=j) (by omega) h

theorem shift (l:i≤s) (h:u=Jet.digits P a s) :
    Jet.digits P (a+i) (s-i)=u/2^i := by
  rw [chunk (by omega) h,Nat.mod_eq_of_lt]
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),←Nat.pow_add,show s-i+i=s by omega,h]
  exact Jet.width _ _ _


end
end Interval.Eight.Little
