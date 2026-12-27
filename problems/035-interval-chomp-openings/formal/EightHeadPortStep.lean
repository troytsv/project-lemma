import EightHeadPortRules
namespace Interval.Eight.Port
open Cube
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
variable {a i j k m n p q r t x y z u v : Nat} {P Q:Board}


theorem geometry (lo:31≤a) (l:i<41) (a1:act a i x) (b:j<40) :
    D a 8 x (slot a j) ↔ D 31 8 (if i=40 then 15 else slot 31 i) (slot 31 j) := by
  unfold act at a1
  split at a1
  · rw [ite_eq_left (by omega)]
    unfold slot D;(repeat' split)<;>omega
  rw [ite_eq_right (by omega),a1];unfold slot D;(repeat' split)<;>omega

theorem slotCut (lo:31≤a) (l:i<41) (a1:act a i x) (b:j<40) :
    (strike m i).testBit j ↔ m.testBit j ∧ ¬D a 8 x (slot a j) := by
  have v:=(maskOk ⟨i,l⟩).2 ⟨j,b⟩
  dsimp only at v
  rw [geometry lo l a1 b,←v,strike,Nat.testBit_xor,Nat.testBit_and]
  have e:(if i=40 then 2^40 else 0 : Nat).testBit j=false:=by
    split
    · exact (by decide +kernel : ∀ k:Fin 40,(2^40:Nat).testBit k.val = false) ⟨j,b⟩
    exact (by simp)
  rw [e,Bool.xor_false,Bool.and_eq_true]

theorem coreCut (h:i<41) : (strike m i).testBit 40 ↔
    (if i=40 then ¬m.testBit 40 else m.testBit 40 = true) := by
  rw [strike,Nat.testBit_xor,Nat.testBit_and,(maskOk ⟨i,h⟩).1,Bool.and_true]
  split
  · rw [show (2^40:Nat).testBit 40 = true by decide]
    cases (m.testBit 40) <;> decide
  simp

structure Seen (a:Nat) (P:Board) (m:Nat) : Prop where
  slots:∀ j,j<40 → (m.testBit j ↔ P (slot a j))
  middle:m.testBit 40 ↔ pop P 15 (a-8)%2=1
  cap:∀ x,P x → initial a x ∧ (x<a+9 ∨ 2*a-7≤x ∧ x<2*a+8)

theorem Seen.route (s:Seen a P m) (lo:31≤a) (p:P x) : ∃ i,i<41 ∧ act a i x := by
  obtain ⟨l,r⟩:=s.cap _ p
  unfold initial hole at l
  by_cases e:x<15
  · exact ⟨x,by omega,by unfold act slot;(repeat' split)<;>omega⟩
  by_cases e:x<a-8
  · exact ⟨40,by decide,by rw [act,ite_eq_left rfl];omega⟩
  by_cases e:x<a+9
  · exact ⟨x-(a-16),by omega,by unfold act slot;(repeat' split)<;>omega⟩
  exact ⟨x-(2*a-32),by omega,by unfold act slot;(repeat' split)<;>omega⟩

theorem Seen.choose (s:Seen a P m) (l:i<41) (p:m.testBit i) :
    ∃x,P x ∧ act a i x:=by
  by_cases e:i=40
  · subst i
    have :=s.middle.mp p
    obtain ⟨x,l,r,p⟩:=popPoint (l:=15) (r:=a-8) (P:=P) (by omega)
    exact ⟨x,p,by rw [act,ite_eq_left rfl];omega⟩
  exact ⟨_,(s.slots _ (by omega)).mp p,by rw [act,ite_eq_right e]⟩

theorem Seen.step (s:Seen a P m) (lo:31≤a) (h:i<41) (v:act a i x) (p:P x) :
    Seen a (cut a 8 P x) (strike m i) := by
  refine ⟨?_,?_,fun _ l=>s.cap _ l.1⟩
  · intro j b;rw [slotCut lo h v b,s.slots _ b];rfl
  rw [coreCut h,s.middle]
  unfold act at v
  split at v
  · rw [ite_eq_left (by omega)]
    have :=popDrop (Q:=cut a 8 P x) v.1 v.2 p (by
      intro z l r;rw [cut];apply and_congr_right;intro _;unfold D;omega)
    omega
  rw [ite_eq_right (by omega)]
  have e : x<15 ∨ a-8≤x:=by unfold slot at v;(repeat' split at v)<;>omega
  rw [show pop (cut a 8 P x) 15 (a-8)=pop P 15 (a-8) by
    apply popEq;intro z l r;rw [cut];apply and_iff_left;unfold D;omega]

#print axioms Seen.step
end
end Interval.Eight.Port

