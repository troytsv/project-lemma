import EightQuietVPlane
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}

theorem size (h:n<128) (u:Nat) : address u n<2^20 := by unfold address;omega

theorem row (_h:n<128) (u i:Nat) :
    (address u n).testBit i = if i<7 then true else if i<13 then u.testBit (i-7)
      else n.testBit (i-13) := by
  rw [address,Nat.testBit_two_pow_mul_add _ (by omega),Nat.testBit_two_pow_mul_add _ (by omega),
    show 127=2^7-1 by decide,Nat.testBit_two_pow_sub_one,show 64=2^6 by decide,Nat.testBit_mod_two_pow]
  by_cases k:i<7
  · simp [k,show i<13 by omega]
  by_cases d:i<13
  · simp [k,d,show i-7<6 by omega]
  simp [k,d]

theorem take_at (h:n<128) (u p:Nat) :
    (take p).testBit (n+128*(u%64)) = p.testBit (address u n) := by
  have z : n+128*(u%64)<2^13 := by omega
  rw [take,Nat.testBit_and,sky_ok z,Bool.and_true]
  apply Packed.up_ok (by omega) _ _ (Nat.le_refl _)
  · intro k d w l f
    rw [row h,lens]
    by_cases m:k<7
    · rw [ite_eq_left m,ite_eq_left m,sky_ok l]
    have b : n+128*(u%64) = 2^7*(u%2^6)+n:=by omega
    by_cases t:k<13
    · rw [ite_eq_right m,ite_eq_right m,ite_eq_left t,ite_eq_left t,plane_ok _ _ _ d,
        f _ (by omega),b,Nat.testBit_two_pow_mul_add _ h,ite_eq_right m,Nat.testBit_mod_two_pow]
      simp [l,show k-7<6 by omega]
    rw [ite_eq_right m,ite_eq_right m,ite_eq_right t,ite_eq_right t,plane_ok _ _ _ (by omega),
      f _ (by omega),b,Nat.testBit_two_pow_mul_add _ h,ite_eq_left (by omega)]
    simp [l]
  intro k l
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le z (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (size h _) (Nat.pow_le_pow_right (by decide) l))]

theorem climb_at (h:n<128) (u p:Nat) :
    (climb p).testBit (address u n) ↔ ∃ i,i<6 ∧ p.testBit (Tower.fall (address u n) (i+1)) := by
  rw [climb,some_eq]
  apply exists_congr;intro i;apply and_congr_right;intro l
  rw [lift_ok (by omega) (size h _) _,jam_ok (by omega)
    (Nat.lt_of_le_of_lt (Nat.sub_le ..) (size h _)),row h,ite_eq_left (by omega),Bool.true_and,
    Tower.fall,ite_eq_left (by omega),show 20-(6-i)=13+(i+1) by omega]

theorem sheet_at (hg:g=3∨g=4) (hs:s<8) (h:n<128) (u:Nat) :
    (sheet g u (normal s)).testBit n = (Tower.table g s).testBit (address u n) := by
  have q:=sample hg hs
  rw [sweep,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at q
  unfold sheet
  rw [Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and,Nat.testBit_shiftRight,Nat.add_comm _ n,←take_at h,
    q.1];rfl

theorem tail_at (hg:g=3∨g=4) (hs:s<8) (h:n<128) (u:Nat) :
    (tail g u (normal s)).testBit n ↔ ∃ i,i<6 ∧
        (Tower.table g s).testBit (Tower.fall (address u n) (i+1)) := by
  have q:=sample hg hs
  rw [sweep,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at q
  unfold tail
  rw [Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and,Nat.testBit_shiftRight,Nat.add_comm _ n,←climb_at h,
    ←take_at h,q.2];rfl

end
end Interval.Eight.Little
