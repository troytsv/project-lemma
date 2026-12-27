import EightQuietLastSpec
namespace Interval.Eight.Last
noncomputable section
open Quiet Cube
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
variable {a m n i j b d h l t w x y z r K W g u v : Nat} {P Q:Board} {B:Data} {J:Mark}

def seat (a i:Nat) := if i<6 then a+i else if i<12 then 2*a-13+i else 3*a-20+i
def Act (a i x:Nat) := if i=19 then a+6≤x ∧ x<2*a-7 else x=seat a i

theorem motion (lo:31≤a) (h:i<20) (t:Act a i x) (b:j<19) :
    D a 8 x (seat a j) ↔ D 31 8 (if i=19 then 37 else seat 31 i) (seat 31 j) := by
  unfold Act at t
  split at t
  · rw [ite_eq_left (by omega)];unfold seat D;(repeat' split) <;> omega
  rw [ite_eq_right (by omega),t];unfold seat D;(repeat' split) <;> omega

theorem maskBits : ∀ (i:Fin 20) (j:Fin 19),
    (keep i.val).testBit j.val ↔ ¬D 31 8 (if i.val=19 then 37 else seat 31 i.val) (seat 31 j.val) := by
  unfold D;decide +kernel

theorem slotCut (lo:31≤a) (h:i<20) (t:Act a i x) (b:j<19) :
    (strike m i).testBit j ↔ m.testBit j ∧ ¬D a 8 x (seat a j) := by
  have v:=maskBits ⟨i,h⟩ ⟨j,b⟩
  dsimp only at v
  rw [motion lo h t b,←v,strike,Nat.testBit_xor,Nat.testBit_and]
  have e:(if i=19 then 2^19 else 0 : Nat).testBit j=false:=by
    split
    · exact (by decide +kernel : ∀ k:Fin 19,(2^19:Nat).testBit k.val = false) ⟨j,b⟩
    simp
  rw [e,Bool.xor_false,Bool.and_eq_true]

theorem coreCut (h:i<20) : (strike m i).testBit 19 ↔
    (if i=19 then ¬m.testBit 19 else m.testBit 19 = true) := by
  have k:(keep i).testBit 19 = true:=(by decide +kernel : ∀ i:Fin 20,(keep i.val).testBit 19 = true) ⟨i,h⟩
  rw [strike,Nat.testBit_xor,Nat.testBit_and,k,Bool.and_true]
  split
  · rw [show (2^19:Nat).testBit 19 = true by decide]
    cases (m.testBit 19) <;> decide
  simp

structure Seen (a:Nat) (P:Board) (m:Nat) : Prop where
  front : Front a 8 allPts 0 P
  row : ∀ i,i<a → (P i ↔ i≠a-1)
  slots : ∀ j,j<19 → (m.testBit j ↔ P (seat a j))
  core : m.testBit 19 ↔ pop P (a+6) (2*a-7)%2=1
  cap : ∀ z,P z → (z<2*a-1 ∨ 3*a-8≤z ∧ z<3*a-1)

theorem tall (lo:31≤a) (h:i<20) (t:Act a i x) : a≤x := by
  unfold Act seat at t;(repeat' split at t) <;> omega

theorem Seen.step (s:Seen a P m) (lo:31≤a) (h:i<20) (t:Act a i x) (p:P x) :
    Seen a (cut a 8 P x) (strike m i) := by
  have :=tall lo h t
  refine ⟨s.front.cutAt (Nat.zero_le _),?_,?_,?_,fun _ l=>s.cap _ l.1⟩
  · intro j l;rw [cut,s.row _ l];unfold D;omega
  · intro j b;rw [slotCut lo h t b,s.slots _ b];rfl
  rw [coreCut h,s.core]
  unfold Act at t
  split at t
  · rw [ite_eq_left (by omega)]
    have :=popDrop (Q:=cut a 8 P x) t.1 t.2 p (by
      intro z l r;rw [cut];apply and_congr_right;intro;unfold D;omega)
    omega
  rw [ite_eq_right (by omega)]
  have e : x<a+6 ∨ 2*a-7≤x:=by unfold seat at t;(repeat' split at t) <;> omega
  rw [show pop (cut a 8 P x) (a+6) (2*a-7)=pop P (a+6) (2*a-7) by
    apply popEq;intro z l r;rw [cut];apply and_iff_left;unfold D;omega]

theorem Seen.select (s:Seen a P m) (h:i<20)
    (p:m.testBit i ∨ i=19 ∧ 0<pop P (a+6) (2*a-7)) : ∃ x,P x ∧ Act a i x := by
  unfold Act
  by_cases e:i=19
  · subst i;rw [s.core] at p
    obtain ⟨x,l,r,u⟩:=popPoint (show pop P (a+6) (2*a-7)≠0 by omega)
    exact ⟨x,u,by rw [ite_eq_left rfl];exact ⟨l,r⟩⟩
  exact ⟨_,(s.slots _ (by omega)).mp (p.resolve_right (fun z=>e z.1)),by rw [ite_eq_right e]⟩

theorem Seen.locate (s:Seen a P m) (lo:31≤a) (e:a≤x) (p:P x) : ∃ i,i<20 ∧ Act a i x := by
  by_cases q:x<a+6
  · exact ⟨x-a,by omega,by unfold Act seat;(repeat' split) <;> omega⟩
  by_cases q:x<2*a-7
  · exact ⟨19,by decide,by unfold Act;rw [ite_eq_left rfl];omega⟩
  have :=s.cap _ p
  by_cases q:x<2*a-1
  · exact ⟨x-(2*a-13),by omega,by unfold Act seat;(repeat' split) <;> omega⟩
  exact ⟨x-(3*a-20),by omega,by unfold Act seat;(repeat' split) <;> omega⟩
#print axioms Seen.step
end
end Interval.Eight.Last

