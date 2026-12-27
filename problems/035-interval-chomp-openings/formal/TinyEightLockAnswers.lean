import TinyEightLockView
import TinyEightLockStart3
import TinyEightLockStart4
namespace Interval.Eight.Locks
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 95000
variable {a g m n i j k l z x y t u v r e b s : Nat} {P Q:Board}
open Shelf Jet
variable {K N B H d w q : Nat}

def line (a g i:Nat) (Q:Board) :=
  answer g i (digits Q 0 (low g i)) (digits Q (a-len g i) (len g i))
    (digits Q (a+high g i) (low g i-high g i))
def signal (a g:Nat) (Q:Board) := if g=3 then Port.trigger a Q else Jet.trigger a Q

theorem Fresh.moveAt (F:Fresh a g P) (l:i<g+7) :
    goodAt a 8 (Shelf.trigger a g) P i ↔ line a g i (below a g P) := by
  obtain ⟨k,n,c,j⟩:∃ k n,Book g k n ∧ Jobs g k n := by
    rcases F.hg with rfl|rfl
    · exact ⟨_,_,Book3.accepted,Book3.jobs⟩
    exact ⟨_,_,Book4.accepted,Book4.jobs⟩
  rw [goodAt,and_iff_right (F.fixed l)]
  exact solve F.lo F.hg c (j _ l) (F.read l) l (width _ _ _) (width _ _ _) (F.force l)

theorem chain (e:y=x+n) : digits P x n+2^n*digits P y k=digits P x (n+k) := by
  apply Nat.eq_of_testBit_eq;intro j
  rw [Nat.add_comm,Nat.testBit_two_pow_mul_add _ (width _ _ _)]
  split
  · rename_i q
    exact Bool.eq_iff_iff.mpr ((digBit _ _ q).trans (digBit _ _ (by omega)).symm)
  by_cases z:j<n+k
  · apply Bool.eq_iff_iff.mpr
    rw [digBit _ _ (by omega),digBit _ _ z,show y+(j-n)=x+j by omega]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width _ _ _) (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem pref (u:k≤n) : digits P x k=digits P x n%2^k := by
  rw [Shelf.slice (n:=n) (k:=0) (by omega) (show x=x+0 from rfl),Nat.pow_zero,Nat.div_one]

theorem final (e:y=x+k) : digits P y n=digits P x (n+k)/2^k := by
  have p:=width P x (n+k)
  rw [Nat.pow_add] at p
  have q:digits P x (n+k)/2^k < 2^n := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr p
  rw [Shelf.slice (n:=n+k) (k:=k) (by omega) e,Nat.mod_eq_of_lt q]

theorem digits_zero (Q:Board) (x:Nat) : digits Q x 0=0 :=rfl

theorem line3 (lo:31≤a) :
    (∃ i,i<3+7 ∧ line a 3 i Q) ↔ Port.trigger a Q := by
  have e:(∃ i,i<3+7 ∧ line a 3 i Q) ↔ (line a 3 1 Q ∨ line a 3 3 Q ∨ line a 3 9 Q):=by
    constructor
    · rintro ⟨i,_,z⟩
      by_cases q:i=1 ∨ i=3 ∨ i=9
      · rcases q with rfl|rfl|rfl <;>simp [z]
      have w:mask 3 i=0:=by unfold mask;split <;>repeat' first|rfl|omega|split
      simp [line,answer,w] at z
    rintro (z|z|z) <;>exact ⟨_,by decide,z⟩
  rw [e]
  simp only [line,answer,refBits,mask,Port.trigger,Port.fire,Bool.or_eq_true,low,high,len]
  simp only [show 3-3=0 from rfl,Nat.add_zero,
    show 9-7=2 from rfl,show min (2*3-5) (7-1)=1 from rfl,show min (2*3-5) (7-3)=1 from rfl,
    show min (2*3-5) (7-9)=0 from rfl]
  rw [chain (show a=a-1+1 by omega),chain (show a=a-1+1 by omega)]
  simp only [digits_zero, Nat.pow_zero,Nat.one_mul,Nat.zero_add]
  rw [pref (n:=9) (k:=1) (by decide),pref (n:=9) (k:=3) (by decide),
    pref (x:=a-1) (n:=10) (k:=1+1) (by decide),pref (x:=a-1) (n:=10) (k:=1+3) (by decide),
    final (n:=9-2) (show a+2=a-1+3 by omega),or_assoc]
  rfl

set_option exponentiation.threshold 8192
theorem line4 (lo:31≤a) :
    (∃ i,i<4+7 ∧ line a 4 i Q) ↔ Jet.trigger a Q := by
  have e:(∃ i,i<4+7 ∧ line a 4 i Q) ↔
      (line a 4 0 Q ∨ line a 4 1 Q ∨ line a 4 4 Q ∨ line a 4 10 Q):=by
    constructor
    · rintro ⟨i,_,z⟩
      by_cases q:i=0 ∨ i=1 ∨ i=4 ∨ i=10
      · rcases q with rfl|rfl|rfl|rfl <;>simp [z]
      have w:mask 4 i=0:=by unfold mask;split <;>repeat' first|rfl|omega|split
      simp [line,answer,w] at z
    rintro (z|z|z|z) <;>exact ⟨_,by decide,z⟩
  rw [e]
  have last:line a 4 10 Q ↔ digits Q (a+5) 6=0 ∧
      m12.testBit (digits Q 0 11+2048*(digits Q (a-3) 8/128)) := by
    change m12.testBit (digits Q 0 11+2048*(digits Q a 0+1*digits Q (a+4) 7)) ↔ _
    rw [digits_zero,Nat.one_mul,Nat.zero_add,←chain (n:=1) (k:=6) (show a+5=a+4+1 by omega),
      final (n:=1) (show a+4=a-3+7 by omega)]
    by_cases k:digits Q (a+5) 6=0
    · rw [and_iff_right k,k,Nat.mul_zero,Nat.add_zero]
    have b:m12<2^4096:=by decide +kernel
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [k]
  rw [last]
  change ((m2.testBit (digits Q 0 1 + 2*(digits Q (a-3) 3+2^3*digits Q a 1))) ∨
      m3.testBit (digits Q 0 2 + 4*(digits Q (a-3) 3+2^3*digits Q a 2)) ∨
      m6.testBit (digits Q 0 5 + 32*(digits Q (a-2) 2+2^2*digits Q a 5)) ∨ _) ↔ _
  rw [chain (show a=a-3+3 by omega),chain (show a=a-3+3 by omega),chain (show a=a-2+2 by omega),
      pref (k:=1) (n:=11) (x:=0) (by decide),pref (k:=2) (n:=11) (by decide),pref (x:=0) (k:=5) (n:=11) (by decide),
      pref (k:=3+1) (n:=8) (by decide),pref (k:=3+2) (n:=8) (by decide),
      final (n:=2+5) (show a-2=a-3+1 by omega)]
  simp only [Jet.trigger,Jet.fire,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,or_assoc]

end
end Interval.Eight.Locks
