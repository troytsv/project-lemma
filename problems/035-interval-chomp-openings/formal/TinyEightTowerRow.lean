import TinyEightTowerRule
import EightHeadTowerView
import EightJetDigits
namespace Interval.Eight.Tower
open Cube
noncomputable section
variable {a g w s x i j k : Nat} {P:Board}
set_option maxHeartbeats 1400000

def word (a:Nat) (P:Board) := 2^13 * Jet.digits P (2*a-7) 7 + Jet.digits P (a-7) 13
theorem rowRead (_lo:31≤a) (fr:Front a 8 allPts 0 P) (full:∀ i,i<a-7→P i)
    (cap:∀ i,P i→i<2*a) : Row a P (word a P) := by
  have h:=Jet.width P (a-7) 13
  refine ⟨fr,full,cap,?_,?_⟩
  · have:=Jet.width P (2*a-7) 7;unfold word;omega
  intro i u
  rw [word,Nat.testBit_two_pow_mul_add _ h,pt]
  split
  · exact Jet.digBit _ _ (by omega)
  exact Jet.digBit _ _ (by omega)

theorem Row.drop (lo:31≤a) (b:Row a P w) (l:i<20) (p:w.testBit i) :
    Row a (cut a 8 P (pt a i)) (fall w i) := by
  refine ⟨b.front.cutAt (Nat.zero_le _),fun y u=>⟨b.full y u,by unfold D pt;split <;>omega⟩,
    fun y h=>b.cap _ h.1,?_,?_⟩
  · unfold fall
    have:=b.small
    have:=Nat.two_pow_pos i
    split
    · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    omega
  intro j r
  rw [fall_bit p,b.read _ r,cut]
  apply and_congr_right;intro _
  unfold D pt
  split <;>split <;>omega

theorem Row.side (lo:31≤a) (_b:Row a P w) (h:Shape a P s) (l:i<20) :
    Shape a (cut a 8 P (pt a i)) s := by
  obtain ⟨t,f,rfl⟩:=h
  have e:∀ y,a+6≤y → y<2*a-7 → (cut a 8 P (pt a i) y ↔ P y):=by
    intro y d r;apply and_iff_left;unfold D pt;split <;>omega
  refine ⟨t,?_,?_⟩
  · rw [Chain.First,Chain.stock,popEq e]
    rcases f with f|⟨j,r,p,z⟩
    · exact Or.inl f
    exact Or.inr ⟨j,r,(e _ j r).mpr p,fun x l u t=>z _ l u t.1⟩
  rw [Chain.stock,Chain.stock,popEq e]

theorem Row.mid (lo:31≤a) (b:Row a P w) (l:a+6≤x) (u:x<2*a-7) :
    Row a (cut a 8 P x) w := by
  refine ⟨b.front.cutAt (Nat.zero_le _),fun y v=>⟨b.full y v,by unfold D;omega⟩,
    fun y h=>b.cap _ h.1,b.small,?_⟩
  intro j r
  rw [b.read _ r]
  symm;apply and_iff_left;unfold D pt;split <;>omega

theorem Row.lowView (lo:31≤a) (b:Row a P w) (l:i≤6) :
    View a (cut a 8 P i) (viewKey i w) := by
  refine ⟨?_,?_⟩
  · have pos:=Nat.two_pow_pos i
    have h:frontBits i<2^6:=by unfold frontBits;split <;> omega
    have:=Nat.pow_le_pow_right (by decide:0<2) (by omega:7+i≤13)
    have:=Nat.mod_lt w (Nat.two_pow_pos (7+i))
    unfold viewKey;omega
  intro j r
  rw [key_bit l,cut]
  by_cases z:j<6
  · rw [cell,ite_eq_left z]
    have q:=b.full j (by omega)
    simp only [z,true_and,q,show ¬6≤j by omega,false_and,or_false];unfold D;omega
  rw [b.read _ (by omega:j-6<20),cell,ite_eq_right z,pt,ite_eq_left (by omega),
    show a-7+(j-6)=a-13+j by omega]
  simp only [z,false_and,false_or,show 6≤j by omega,true_and]
  rw [and_comm]
  apply and_congr_right;intro _;unfold D;omega

theorem key_at (_s:w<2^20) (i j:Nat) :
    (hiKey i w).testBit j ↔ i≤j ∧ w.testBit (13+j) := by
  rw [hiKey,Nat.mul_comm,←Nat.add_zero (2^i*_),Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos i)]
  split
  · rename_i u;simp [show ¬i≤j by omega]
  rw [Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,show j-i+i+13=13+j by omega]
  simp [show i≤j by omega]

theorem Row.lowHigh (lo:31≤a) (b:Row a P w) (l:i≤6) :
    hiKey i w = Jet.digits (cut a 8 P i) (2*a-7) 7 := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [key_at b.small]
  by_cases h:j<7
  · rw [Jet.digBit _ _ h,b.read _ (by omega),pt,ite_eq_right (by omega),show 13+j-13=j by omega,
      cut,and_comm]
    apply and_congr_right;intro _;unfold D;omega
  have z:=Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.small (Nat.pow_le_pow_right (by decide) (by omega:20≤13+j)))
  have y:=Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Jet.width (cut a 8 P i) (2*a-7) 7)
    (Nat.pow_le_pow_right (by decide) (by omega:7≤j)))
  simp [z,y]

end
end Interval.Eight.Tower
