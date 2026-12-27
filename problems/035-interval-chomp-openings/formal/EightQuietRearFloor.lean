import EightQuietRearShape
namespace Interval.Eight.Rear
noncomputable section
open Quiet
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
variable {a m n i j b d h l t w x y z r K : Nat} {P Q:Board} {B:Data} {J:Mark}

theorem Seen.route (s:Seen a P m) (lo:31≤a) (p:P x) : ∃ i,i<55 ∧ Act a i x := by
  by_cases e:x<6
  · exact ⟨x,by omega,by unfold Act seat;(repeat' split) <;> omega⟩
  by_cases e:x<20
  · exact ⟨x+13,by omega,by unfold Act seat;(repeat' split) <;> omega⟩
  by_cases e:x<a-7
  · exact ⟨54,by decide,by unfold Act;rw [ite_eq_left rfl];omega⟩
  by_cases e:x<a+6
  · exact ⟨x-(a-13),by omega,by unfold Act seat;(repeat' split) <;> omega⟩
  by_cases e:x<a+13
  · exact ⟨x-(a-27),by omega,by unfold Act seat;(repeat' split) <;> omega⟩
  have := s.cap _ p
  exact ⟨x-(2*a-41),by omega,by unfold Act seat;(repeat' split) <;> omega⟩

theorem Seen.choose (s:Seen a P m) (h:i<55) (p:m.testBit i) : ∃ x,P x ∧ Act a i x := by
  unfold Act
  by_cases e:i=54
  · subst i
    have :=s.core.mp p
    obtain ⟨x,l,r,u⟩:=popPoint (show pop P 20 (a-7)≠0 by omega)
    exact ⟨x,u,by rw [ite_eq_left rfl];exact ⟨l,r⟩⟩
  exact ⟨_,(s.slots i (by omega)).mp p,by rw [ite_eq_right e]⟩

theorem Seen.view (s:Seen a P m) : Cube.View a P (m%2^19) := by
  refine ⟨Nat.mod_lt _ (by decide),?_⟩
  intro j l
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,and_iff_right l,s.slots _ (by omega)]
  unfold seat Cube.cell;rw [ite_eq_left l]

theorem Seen.pressure (s:Seen a P m) (lo:31≤a) : tally m 19 9 ≤ pop P 6 (a-16) := by
  apply Nat.le_trans _ (monoPop _ (show 6+9≤a-16 by omega))
  apply Nat.le_of_eq;apply tracks
  intro j h
  rw [s.slots _ (by omega),show seat a (19+j)=6+j by unfold seat;(repeat' split) <;> omega]

theorem Seen.fare_ok (s:Seen a P m) (lo:31≤a) : pop P 6 (a-7)%2=fare m := by
  have u : tally m 19 14=pop P 6 (6+14) := by
    apply tracks
    intro i l;rw [s.slots _ (by omega),show seat a (19+i)=6+i by unfold seat;(repeat' split) <;> omega]
  unfold fare;rw [u,Rim.popAdd P (show 6≤20 by decide) (show 20≤a-7 by omega)]
  have e : (if m.testBit 54 then 1 else 0) = pop P 20 (a-7)%2 := by
    split
    · next z=>exact (s.core.mp z).symm
    next z=>have u:=mt s.core.mpr z;omega
  rw [show 6+14=20 by rfl,e,Nat.add_mod,Nat.add_mod (pop P 6 20) (pop P 20 (a-7)%2),Nat.mod_mod]

theorem Seen.roof (s:Seen a P m) (lo:31≤a) (e:m%2^54<2^33) : Cube.Roof a P := by
  intro x p
  obtain ⟨i,h,t⟩:=s.route lo p
  by_cases z:i<54
  · have eq : x=seat a i := by unfold Act at t;rw [ite_eq_right (by omega)] at t;exact t
    by_cases l:i<33
    · unfold seat at eq;(repeat' split at eq) <;> omega
    have v:=Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e
      (Nat.pow_le_pow_right (by decide:0<2) (show 33≤i by omega)))
    have v1 : (m%2^54).testBit i := by
      rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨z,(s.slots _ z).mpr (eq ▸ p)⟩
    rw [v] at v1;contradiction
  unfold Act at t;rw [ite_eq_left (by omega)] at t;omega

theorem Seen.finish (s:Seen a P m) (lo:31≤a) (law:Law a J B) (ok:floor B m) :
    Loss a 8 J P := by
  simp only [floor,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact law.floor s.view (Nat.le_trans ok.1.2 (s.pressure lo)) (s.roof lo ok.1.1)
    (s.fare_ok lo) ok.2

theorem Seen.left (s:Seen a P m) (lo:31≤a) (p:4≤tally m 19 9) (v:P x) :
    3≤pop (cut a 8 P x) 6 (a-16) := by
  have := s.pressure lo
  by_cases t:6≤x ∧ x<a-16
  · have :=popDrop (Q:=cut a 8 P x) t.1 t.2 v (by
      intro z l r;rw [cut];apply and_congr_right;intro;unfold D;omega)
    omega
  rw [show pop (cut a 8 P x) 6 (a-16)=pop P 6 (a-16) by
    apply popEq;intro z l r;rw [cut];apply and_iff_left;unfold D;omega]
  omega
#print axioms Seen.finish
end
end Interval.Eight.Rear

