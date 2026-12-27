import EightHeadRiverWord
namespace Interval.Eight.River
open Quiet Rear
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
variable {a m n i j b d h l t w x y z r K g q : Nat} {P Q:Board} {B:Data} {J:Mark}

open Jet

theorem unpack (b:i<55) :
    (packet q).testBit i ↔ i<13 ∨ 19≤i ∧ i<33 ∨
    13≤i ∧ i<19 ∧ q.testBit (i-13) ∨
    33≤i ∧ i<38 ∧ q.testBit (6+(i-33)) ∨
    41≤i ∧ q.testBit (7+(i-41)) := by
  unfold packet
  simp only [show (64:Nat)=2^6 by rfl,show (32:Nat)=2^5 by rfl,
    Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_two_pow_sub_one]
  by_cases s:q.testBit (i-13) <;> by_cases t:q.testBit (6+(i-33)) <;>
    by_cases u:q.testBit (7+(i-41)) <;> simp [s,t,u] <;> omega

theorem readSlot (lo:31≤a) (cap:∀ z,P z→z<2*a+5) (full:∀ i,i<a→P i)
    (l:7≤y) (u:y≤11) (b:i<54) (keep:¬ D a 8 y (seat a i)) :
    (packet (word a y P)).testBit i ↔ P (seat a i) := by
  have front (j) (h:j<y) : (word a y P).testBit j ↔ P (a+j) := by
    rw [word,digBit _ _ (show j<12 by omega),Nat.zero_add,strip,ite_eq_left h]
  have back (j) (h:y≤j) : (word a y P).testBit j ↔ P (2*a+(j-7)) := by
    by_cases d:j<12
    · rw [word,digBit _ _ d,Nat.zero_add,strip,ite_eq_right (by omega)]
    have t:=Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (width (strip a y P) 0 12) (Nat.pow_le_pow_right (by decide:0<2) (show 12≤j by omega)))
    exact iff_of_false (by unfold word;rw [t];decide) (by intro p;have:=cap _ p;omega)
  rw [unpack (by omega)]
  unfold D seat at keep
  by_cases s:i<13 ∨ 19≤i ∧ i<33
  · exact iff_of_true (by omega) (full _ (by unfold seat;(repeat' split)<;>omega))
  by_cases f:i<19
  · rw [front (i-13) (by omega),show seat a i=a+(i-13) by unfold seat;(repeat' split)<;>omega]
    simp [show ¬i<13 by omega,show ¬19≤i by omega,show 13≤i by omega,f,
      show ¬33≤i by omega,show ¬41≤i by omega]
  by_cases h:i<40
  · have v:6+(i-33)<y:=by (repeat' split at keep)<;>omega
    rw [front _ v,show seat a i=a+(6+(i-33)) by unfold seat;(repeat' split)<;>omega]
    simp [show ¬i<13 by omega,show ¬i<33 by omega,show 33≤i by omega,
      show i<38 by omega,f,show ¬41≤i by omega]
  have v:y≤7+(i-41) ∧ 41≤i:=by (repeat' split at keep)<;>omega
  rw [back _ v.1,show seat a i=2*a+(7+(i-41)-7) by unfold seat;(repeat' split)<;>omega]
  simp [show ¬i<13 by omega,show ¬i<33 by omega,show ¬i<38 by omega,f,v.2]

theorem observed (lo:31≤a) (o:a%2=1) (cap:∀ z,P z→z<2*a+5) (full:∀ i,i<a→P i)
    (l:7≤y) (u:y≤11) : Seen a (cut a 8 P y) (rack y (word a y P)) := by
  have e:Act a (13+y) y := by unfold Act seat;(repeat' split)<;>omega
  constructor
  · intro i b
    rw [rack,slotCut lo (by omega) e b,cut]
    exact and_congr_left (readSlot lo cap full l u b)
  · rw [rack,coreCut (by omega),ite_eq_right (by omega),unpack (by decide),
      popfull (by intro z v b;exact ⟨full _ (by omega),by unfold D;omega⟩)]
    have t:=(Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (width (strip a y P) 0 12) (Nat.pow_le_pow_right (by decide:0<2) (show 12≤7+(54-41) by decide))))
    unfold word
    rw [t];simp;omega
  rintro z ⟨p,d⟩;have:=cap _ p;unfold D at d;omega

#print axioms observed
end
end Interval.Eight.River

