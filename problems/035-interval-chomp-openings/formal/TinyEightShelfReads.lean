import TinyEightShelfDigits
namespace Interval.Eight.Shelf
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 95000
variable {a g m n i j k l z x y t u v r e b s : Nat} {P Q:Board}
open Jet
namespace BoardAt
variable (d:BoardAt a g P)
include d
theorem earlyBit (l:y=1 ∨ y=3 ∨ y=5) :
    Roof.fire a g y P = early g (left a P) (right a P) y := by
  have:=d.lo;have q:=d.mode
  have r:digits P (3*a-7+y) (7-y)=right a P%128/2^y:=by
    rw [slice (x:=3*a-7) (n:=12) (k:=y) (by omega) rfl]
    unfold right;rcases l with rfl|rfl|rfl <;>omega
  have t:Roof.fuel a g P=left a P%128/2^(7-g):=by
    rw [Roof.fuel,slice (x:=2*a-7) (n:=14) (k:=7-g) (by omega) (by omega)]
    unfold left;rcases q with rfl|rfl <;>omega
  rw [Roof.fire,Roof.window,r,slice (x:=2*a-7) (n:=14) (k:=7) (by omega) (by omega),
    Roof.tick,t,Roof.wet,slice (y:=3*a) (x:=3*a-7) (n:=12) (k:=7) (by omega) (by omega)]
  rfl

theorem lateBit (l:b=4 ∨ b=6 ∨ b=8 ∨ b=10) :
    Sunset.word a (a-b) P=endKey (left a P) (right a P) (peak a P) b := by
  have q:=d.lo;have m:=d.mode
  have t:digits P (2*a-5) 12=left a P/4:=by
    rw [slice (x:=2*a-7) (n:=14) (k:=2) (by omega) (by omega)]
    have:=width P (2*a-7) 14
    unfold left;omega
  have e:bit P (2*a+(a-b-1))=if b≤6 then (right a P/2^(6-b))%2 else 1:=by
    split
    · have h:=slice (P:=P) (x:=3*a-7) (n:=12) (k:=6-b) (j:=1)
        (by omega) (show 2*a+(a-b-1)=3*a-7+(6-b) by omega)
      rw [digits,digits,Nat.add_zero,Nat.pow_zero,Nat.mul_one,Nat.zero_add] at h
      exact h
    exact bit1 (d.high _ (by omega) (by omega))
  rw [Sunset.word,t,e,slice (x:=4*a-17) (n:=13) (k:=10-b) (by omega) (by omega)]
  rfl
end BoardAt

theorem scanEq (g t u r:Nat) :
    pressure g t u r ↔
    (( ( (∃ y,y<6 ∧ first g t y) ∨ (∃ y,6≤y ∧ y<14 ∧ next t y)) ∨
      last g t u) ∨ (∃ y,(y=1 ∨ y=3 ∨ y=5) ∧ early g t u y)) ∨
      (∃ b,(b=4 ∨ b=6 ∨ b=8 ∨ b=10) ∧ g<b ∧ late g t u r b) := by
  simp only [pressure,Bool.or_eq_true,List.any_eq_true,List.mem_range,
    List.mem_cons,List.not_mem_nil,or_false,Bool.and_eq_true,decide_eq_true_eq]
  have e:(∃ j,j<8 ∧ next t (j+6)) ↔ (∃ y,6≤y ∧ y<14 ∧ next t y) := by
    constructor
    · rintro ⟨j,l,h⟩;exact ⟨_,by omega,by omega,h⟩
    rintro ⟨y,l,h,u⟩;exact ⟨y-6,by omega,by rwa [show y-6+6=y by omega]⟩
  exact or_congr (or_congr (or_congr (or_congr Iff.rfl e) Iff.rfl) Iff.rfl) Iff.rfl
end
end Interval.Eight.Shelf
