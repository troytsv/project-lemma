import TinyEightLockTerrain
namespace Interval.Eight.Locks
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 95000
variable {a g m n i j k l z x y t u v r e b s : Nat} {P Q:Board}
open Shelf Jet
variable {K N B H d w q : Nat}
namespace Fresh
variable (f:Fresh a g P)
include f

theorem read (l:i<g+7) : Row a g (cut a 8 P i) (beginWith a g i P) := by
  have lo:=f.lo;have hg:=f.hg
  have p:east a g i P<2^(len g i):=width _ _ _
  have m:west a g i P<2^11:=Nat.lt_of_lt_of_le (width _ _ _) (Nat.pow_le_pow_right (by decide)
    (show low g i≤11 by unfold low;omega))
  refine ⟨?_,?_⟩
  · intro j u
    rw [beginWith,plan,pack,Nat.testBit_two_pow_mul_add _ (startBound hg i),slot]
    split
    · rename_i h
      have b:(2^(g+7)-1:Nat).testBit i:=by rw [Nat.testBit_two_pow_sub_one];exact decide_eq_true l
      rw [start,Cube.erase b,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,cut]
      have act:P j↔j<g+7:=by
        refine ⟨fun v=>?_,fun v=>f.fixed v⟩
        have w:=f.hold.1.1 j v;unfold field hole rest at w;omega
      rw [act];unfold D;omega
    rw [Nat.testBit_two_pow_mul_add _ m]
    by_cases s:j<22
    · rw [ite_eq_left s,ite_eq_left (by omega),west,cut]
      by_cases a0:j-11<low g i
      · rw [digBit _ _ a0,Nat.zero_add,below,slide,and_iff_right (show zone a g (j-11)
            from .inl (by unfold low at a0;omega)),and_iff_left (by unfold D rest;unfold low at a0;omega)]
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width _ _ _) (Nat.pow_le_pow_right (by decide)
          (show low g i≤j-11 by omega)))]
      simp only [Bool.false_eq_true,false_iff]
      intro h;apply h.2;unfold low at a0;unfold D rest;omega
    rw [ite_eq_right s,ite_eq_right (by omega),Nat.testBit_two_pow_mul_add _ (wingBound p),
      show j-11-11=j-22 by omega]
    by_cases m0:j-22<7
    · have t:2^(7-len g i)-2^(low g i)<2^(7-len g i):=by
        have:=Nat.two_pow_pos (7-len g i);have:=Nat.two_pow_pos (low g i);omega
      rw [ite_eq_left m0,wing,Nat.testBit_two_pow_mul_add _ t,cut]
      split
      · rename_i a0
        rw [ran,and_iff_left a0]
        constructor
        · intro w
          refine ⟨?_,by unfold D rest;unfold low at w;omega⟩
          rw [show rest a g+a-7+(j-22)=rest a g+(a-7+(j-22)) by omega]
          unfold len at a0
          exact f.frozen (by omega) (by omega)
        rintro ⟨_,p⟩;unfold D rest at p;unfold low;omega
      rename_i e
      rw [east,digBit _ _ (by omega),below,slide]
      unfold len low at e
      rw [and_iff_right (show zone a g _ from .inr (by unfold len low;omega)),
        show rest a g+(a-len g i+(j-22-(7-len g i)))=rest a g+a-7+(j-22) by unfold len low;omega,
        and_iff_left (by unfold D rest;omega)]
    rw [ite_eq_right m0,←Nat.add_zero (2^(high g i)*_),Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos _),
        show j-22-7=j-29 by omega,cut]
    split
    · rename_i e
      rw [Nat.zero_testBit];simp only [Bool.false_eq_true,false_iff]
      intro p;apply p.2;unfold high low at e;unfold D rest;omega
    rename_i e
    by_cases h:j-29<low g i
    · rw [top,digBit _ _ (by omega),below,slide,
        and_iff_right (show zone a g _ from .inr (by omega)),
        show rest a g+(a+high g i+(j-29-high g i))=rest a g+a-7+(j-22) by omega,
        and_iff_left (by unfold high low at e;unfold low at h;unfold D rest;omega)]
    rw [top,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width _ _ _) (Nat.pow_le_pow_right (by decide)
          (show low g i-high g i≤j-29-high g i by omega)))]
    simp only [Bool.false_eq_true,false_iff]
    intro p;apply p.2;unfold low at h;unfold D rest;omega
  rintro x ⟨p,k⟩
  have q:=f.hold.1.1 x p
  unfold D at k
  unfold field hole rest at q
  by_cases h:x<11
  · exact ⟨x,by omega,by unfold slot;rw [ite_eq_left h]⟩
  by_cases e:x<rest a g+11
  · refine ⟨x-rest a g+11,?_,?_⟩
    · unfold rest at *;omega
    unfold slot;unfold rest at *
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    omega
  refine ⟨22+(x-(rest a g+a-7)),?_,?_⟩
  · unfold rest at *;omega
  unfold slot;unfold rest at *
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  omega
end Fresh
end
end Interval.Eight.Locks
