import EightQuietRearFloor
namespace Interval.Eight.Rear
noncomputable section
open Quiet
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
variable {a m n i j b d h l t w x y z r K : Nat} {P Q:Board} {B:Data} {J:Mark}

def Known (K n m:Nat) := ∃ i,i<n ∧ key K i=m

theorem atKnown (v:atKey B K n m w) : floor B m ∨ Known K n m := by
  unfold atKey at v
  split at v
  · exact .inl v
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
  exact .inr ⟨_,v⟩

theorem answerEntry (v:answered B K n m w) : trigger B m ∨
    ∃ i,i<55 ∧ m.testBit i ∧ (floor B (strike m i) ∨ Known K n (strike m i)) := by
  simp only [answered,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at v
  exact v.imp_right (fun p=>⟨_,p.1.1,p.1.2,atKnown p.2⟩)

theorem solved (s:Seen a P m) (lo:31≤a) (law:Law a J B) (tab:Table B K n)
    (goal:floor B m ∨ Known K n m) : Loss a 8 J P := by
  induction r:count P (3*a) using Nat.strongRecOn generalizing P m with
  | ind _ ih =>
    rcases goal with h|⟨i,l,rfl⟩
    · exact s.finish lo law h
    obtain ⟨w,v⟩:=tab.1 _ l
    rw [Nat.zero_add,checks,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at v
    refine recursion.mpr ⟨?_,?_⟩
    · rw [law.mark s.view (by have :=s.pressure lo;omega)]
      exact fun h=>Bool.false_ne_true (v.1.1.symm.trans h)
    rintro ⟨x,q,xloss⟩
    obtain ⟨j,hj,t⟩:=s.route lo q
    have u:=Jet.get v.2 hj
    have sx:=s.step lo hj t q
    rw [Bool.or_eq_true] at u
    rcases u with nothere|win
    · simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at nothere
      unfold Act at t;rw [ite_eq_right nothere.1] at t
      have h:=(s.slots _ (show j<54 by omega)).mpr (t ▸ q)
      rw [nothere.2] at h;contradiction
    rcases answerEntry win with lit|⟨k,hk,p,rem⟩
    · exact (recursion.mp xloss).1 ((law.mark sx.view (s.left lo v.1.2 q)).mpr lit)
    obtain ⟨y,r2,v2⟩:=sx.choose hk p
    have b:=s.cap _ q
    have dec:=size_down (Q:=duo a 8 P x y) (fun _ q=>q.1.1) q (fun q=>q.1.2 (.inl rfl)) (3*a) (by omega)
    exact (recursion.mp xloss).2 ⟨_,r2,ih _ (r ▸ dec) (sx.step lo hk v2 r2) rem rfl⟩
#print axioms solved
end
end Interval.Eight.Rear

