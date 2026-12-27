import EightQuietRearCheck
namespace Interval.Eight.Rear
noncomputable section
open Quiet
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
variable {a m n i j b d h l t w x y z r K : Nat} {P Q:Board} {B:Data} {J:Mark}

def seat (a i:Nat) :=
  if i<6 then i else if i<19 then a-13+i else if i<33 then i-13
  else if i<40 then a-27+i else 2*a-41+i

def Act (a i x:Nat) := if i=54 then 20≤x ∧ x<a-7 else x=seat a i

theorem geometry (lo:31≤a) (h:i<55) (t:Act a i x) (b:j<54) :
    D a 8 x (seat a j) ↔ D 31 8 (if i=54 then 20 else seat 31 i) (seat 31 j) := by
  unfold Act at t
  split at t
  · rw [ite_eq_left (by omega)]
    unfold seat D
    all_goals (repeat' split) <;> omega
  rw [ite_eq_right (by omega),t]
  unfold seat D
  all_goals (repeat' split) <;> omega

theorem maskBits : ∀ (i:Fin 55) (j:Fin 54),
    (keep i.val).testBit j.val ↔ ¬D 31 8 (if i.val=54 then 20 else seat 31 i.val) (seat 31 j.val) := by
  unfold D;decide +kernel

theorem slotCut (lo:31≤a) (h:i<55) (t:Act a i x) (b:j<54) :
    (strike m i).testBit j ↔ m.testBit j ∧ ¬D a 8 x (seat a j) := by
  have v:=maskBits ⟨i,h⟩ ⟨j,b⟩
  dsimp only at v
  rw [geometry lo h t b,←v,strike,Nat.testBit_xor,Nat.testBit_and]
  have e:(if i=54 then 2^54 else 0 : Nat).testBit j=false:=by
    split
    · exact (by decide +kernel : ∀ k:Fin 54,(2^54:Nat).testBit k.val = false) ⟨j,b⟩
    exact (by simp)
  rw [e,Bool.xor_false,Bool.and_eq_true]

theorem keeps : ∀ i:Fin 55,(keep i.val).testBit 54 = true := by decide +kernel

theorem coreCut (h:i<55) : (strike m i).testBit 54 ↔
    (if i=54 then ¬m.testBit 54 else m.testBit 54 = true) := by
  rw [strike,Nat.testBit_xor,Nat.testBit_and,keeps ⟨i,h⟩,Bool.and_true]
  split
  · rw [show (2^54:Nat).testBit 54 = true by decide]
    cases (m.testBit 54) <;> decide
  simp

structure Seen (a:Nat) (P:Board) (m:Nat) : Prop where
  slots : ∀ j,j<54 → (m.testBit j ↔ P (seat a j))
  core : m.testBit 54 ↔ pop P 20 (a-7)%2=1
  cap : ∀ z,P z → (z<a+13 ∨ 2*a-1≤z ∧ z<2*a+13)

theorem Seen.step (s:Seen a P m) (lo:31≤a) (h:i<55) (t:Act a i x) (p:P x) :
    Seen a (cut a 8 P x) (strike m i) := by
  refine ⟨?_,?_,fun _ l=>s.cap _ l.1⟩
  · intro j b;rw [slotCut lo h t b,s.slots _ b];rfl
  rw [coreCut h,s.core]
  unfold Act at t
  split at t
  · rw [ite_eq_left (by omega)]
    have :=popDrop (Q:=cut a 8 P x) t.1 t.2 p (by
      intro z l r;rw [cut];apply and_congr_right;intro;unfold D;omega)
    omega
  rw [ite_eq_right (by omega)]
  have e : x<20 ∨ a-7≤x:=by unfold seat at t;(repeat' split at t) <;> omega
  rw [show pop (cut a 8 P x) 20 (a-7)=pop P 20 (a-7) by
    apply popEq;intro z l r;rw [cut];apply and_iff_left;unfold D;omega]
#print axioms Seen.step
end
end Interval.Eight.Rear

