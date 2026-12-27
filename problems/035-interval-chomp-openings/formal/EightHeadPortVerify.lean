import EightHeadPortStep
import EightHeadPortBook
namespace Interval.Eight.Port
open Cube
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
variable {a i j k m n p q r t x y z u v : Nat} {P Q:Board}


theorem Seen.index (s:Seen a P m) (lo:31≤a) : Index a P (snap m) := by
  refine ⟨by unfold snap;omega,?_⟩
  intro i b
  rw [snap,Nat.add_comm,Nat.testBit_two_pow_mul_add (i:=9) _ (by omega)]
  by_cases d:i<9
  · rw [ite_eq_left d,show (512:Nat)=2^9 by rfl,Nat.testBit_mod_two_pow,decide_eq_true d,
      Bool.true_and,s.slots _ (by omega),slot,ite_eq_left (by omega),cell,ite_eq_left d]
  rw [ite_eq_right d,show (1024:Nat)=2^10 by rfl,Nat.testBit_mod_two_pow,
    decide_eq_true (show i-9<10 by omega),Bool.true_and,Nat.testBit_shiftRight,
    s.slots _ (by omega),show slot a (15+(i-9))=cell a i by unfold slot cell;(repeat' split)<;>omega]

theorem Seen.finish (lo:31≤a) (s:Seen a P m) (d:clear m) : Loss a 8 (trigger a) P := by
  rw [clear,Bool.and_eq_true,decide_eq_true_eq] at d
  have short0:short a P:=by
    intro z v
    obtain ⟨f,r|⟨l,r⟩⟩:=s.cap z v
    · exact ⟨f,r⟩
    have q:=congrArg (fun p:Nat=>p.testBit (z-(2*a-7))) d.1
    simp only [Nat.zero_testBit] at q
    change ((m>>>25)%2^15).testBit (z-(2*a-7))=false at q
    rw [Nat.testBit_mod_two_pow,decide_eq_true (show z-(2*a-7)<15 by omega),Bool.true_and,
      Nat.testBit_shiftRight] at q
    have no:=(s.slots (25+(z-(2*a-7))) (by omega)).mpr
      (by rwa [show slot a (25+(z-(2*a-7)))=z by unfold slot;(repeat' split)<;>omega])
    rw [q] at no;contradiction
  have t : Rear.tally m 9 6=pop P 9 15:=by
    apply Rear.tracks
    intro j b;rw [s.slots _ (by omega),slot,ite_eq_left (by omega)]
  have e:(if m.testBit 40 then 1 else 0)=pop P 15 (a-8)%2:=by
    split
    · exact (s.middle.mp (by assumption)).symm
    have :=mt s.middle.mpr (by assumption);omega
  have p:pick (core a P)=pick (phase m):=by
    rw [core,Rim.popAdd P (show 9≤15 by decide) (by omega),phase,t,e]
    unfold pick
    split <;> split <;> first | rfl | omega
  rw [(s.index lo).endgame lo short0,p]
  exact d.2

def Known (m:Nat) := clear m ∨ ∃ i,i<entries ∧ key data i=m

theorem known (h:member data entries m t) : Known m := by
  unfold member at h
  split at h
  · exact Or.inl h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact Or.inr ⟨_,h⟩

theorem entry (h:answer data entries m t) :
    base m ∨ ∃ i,i<41 ∧ m.testBit i ∧ Known (strike m i) := by
  simp only [answer,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.imp_right (fun z=>⟨_,z.1.1,z.1.2,known z.2⟩)

theorem Seen.play (s:Seen a P m) (lo:31≤a) (goal:Known m) : Loss a 8 (trigger a) P := by
  induction r:count P (3*a) using Nat.strongRecOn generalizing P m with
  | ind _ ih =>
    rcases goal with h|⟨i,l,rfl⟩
    · exact s.finish lo h
    obtain ⟨w,v⟩:=ready _ l
    rw [ok,Bool.and_eq_true,Bool.not_eq_true'] at v
    refine recursion.mpr ⟨?_,?_⟩
    · rw [(s.index lo).triggered lo]
      exact fun h=>Bool.false_ne_true (v.1.symm.trans h)
    rintro ⟨x,q,xloss⟩
    obtain ⟨j,hj,t⟩:=s.route lo q
    have w1:=Jet.get v.2 hj
    have sx:=s.step lo hj t q
    rw [Bool.or_eq_true] at w1
    rcases w1 with nothere|win
    · simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at nothere
      unfold act at t;rw [ite_eq_right nothere.1] at t
      have h:=(s.slots _ (show j<40 by omega)).mpr (t ▸ q)
      rw [nothere.2] at h;contradiction
    rcases entry win with lit|⟨k,hk,p,rem⟩
    · exact (recursion.mp xloss).1 (((sx.index lo).triggered lo).mpr lit)
    obtain ⟨y,r2,v2⟩:=sx.choose hk p
    have b:=(s.cap _ q).2
    have dec:=size_down (Q:=duo a 8 P x y) (fun _ q=>q.1.1) q (fun q=>q.1.2 (.inl rfl)) (3*a) (by omega)
    exact (recursion.mp xloss).2 ⟨_,r2,ih _ (r ▸ dec) (sx.step lo hk v2 r2) rem rfl⟩

theorem Seen.refute (s:Seen a P m) (lo:31≤a) (w:answer data entries m t) :
    ¬Loss a 8 (trigger a) P:=by
  intro l
  rcases entry w with b|⟨i,h,p,d⟩
  · exact (recursion.mp l).1 (((s.index lo).triggered lo).mpr b)
  obtain ⟨x,r,v⟩:=s.choose h p
  exact (recursion.mp l).2 ⟨x,r,(s.step lo h v r).play lo d⟩

#print axioms Seen.play
end
end Interval.Eight.Port

