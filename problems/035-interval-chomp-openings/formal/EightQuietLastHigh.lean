import EightQuietLastLow
namespace Interval.Eight.Last
noncomputable section
open Quiet Cube
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
variable {a m n i j b d h l t w x y z r K W g u v : Nat} {P Q:Board} {B:Data} {J:Mark}

def Kind (a d x:Nat) : Prop :=
  (d=0 ∧ x=6) ∨ (d=1 ∧ 7≤x ∧ x<a-7) ∨ (2≤d ∧ d<8 ∧ x=a-13+(d+4))

theorem Seen.viewHigh (s:Seen a P m) (lo:31≤a) (q:P x) (h:Kind a d x) :
    View a (cut a 8 P x) (shade m d) := by
  unfold Kind at h
  unfold shade
  split
  · exact (s.view lo).center lo (by omega) (by omega)
  have t : cell a (d+4)=x := by unfold cell;split <;>omega
  rw [←t]
  exact (s.view lo).hit lo (by omega) (((s.view lo).sees (by omega) t).mpr q)

theorem Seen.enough (s:Seen a P m) (lo:31≤a) (q:P x) :
    3≤pop (cut a 8 P x) 8 12 := by
  have e : pop P 8 12=4:=popfull (by intro i l r;rw [s.row _ (by omega)];omega)
  by_cases t:8≤x ∧ x<12
  · have:=popDrop (Q:=cut a 8 P x) t.1 t.2 q (by
      intro i l r;rw [cut];apply and_congr_right;intro;unfold D;omega)
    omega
  rw [popfull (by intro i l r;rw [cut,s.row _ (by omega)];unfold D;omega)];decide

theorem large (lo:31≤a) (p:3≤pop Q 8 12) : 3≤pop Q 6 (a-16) := by
  have:=monoPop (l:=8) Q (show 12≤a-16 by omega)
  have:=Rim.popAdd Q (show 6≤8 by decide) (show 8≤a-16 by omega);omega

theorem dropOnce (lo:31≤a) (t:P x) :
    pop (cut a 8 P x) 6 (a-7)+(if 6≤x ∧ x<a-7 then 1 else 0)=pop P 6 (a-7) := by
  split
  · next h=>
      apply popDrop h.1 h.2 t
      intro i l r;rw [cut];apply and_congr_right;intro;unfold D;omega
  rw [Nat.add_zero];apply popEq
  intro i l r;rw [cut,and_iff_left (by unfold D;omega)]

theorem Seen.high (s:Seen a P m) (lo:31≤a) (o:a%2=1) (law:Law a J B)
    (p:P x) (l:6≤x) (h:x<a) (ok:Jet.every (route B m) 8) :
    ¬Loss a 8 J (cut a 8 P x) := by
  have e:=(s.row _ h).mp p
  obtain ⟨d,k,r⟩ : ∃ d,d<8 ∧ Kind a d x := by
    by_cases u:x=6
    · exact ⟨0,by decide,.inl ⟨rfl,u⟩⟩
    by_cases b:x<a-7
    · exact ⟨1,by decide,.inr (.inl ⟨rfl,by omega,b⟩)⟩
    exact ⟨x-(a-9),by omega,.inr (.inr ⟨by omega,by omega,by omega⟩)⟩
  have v:=s.viewHigh lo p r
  have turn:=Jet.get ok k
  simp only [route,Bool.or_eq_true,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at turn
  intro old
  rcases turn with lit|⟨z,t,u,out⟩
  · exact (recursion.mp old).1 ((law.mark v (large lo (s.enough lo p))).mpr lit)
  unfold Kind at r
  have go:cut a 8 P x z := by rw [cut,s.row _ (by omega)];unfold D;omega
  refine (recursion.mp old).2 ⟨z,go,?_⟩
  have nextView : View a (duo a 8 P x z)
      (if z<6 then child (shade m d) z else shade m d) := by
    split
    · next h=>
        have eq:cell a z=z:=by unfold cell;rw [ite_eq_left h]
        have vp:=v.hit lo (by omega) ((v.sees (by omega) eq).mpr go)
        rw [eq] at vp;exact vp
    exact v.center lo (by omega) (by omega)
  refine law.floor nextView ?_ ?_ ?_ out
  · apply large lo
    rw [show pop (cut a 8 (cut a 8 P x) z) 8 12=pop (cut a 8 P x) 8 12 by
      apply popEq;intro i l r;rw [cut,and_iff_left (by unfold D;omega)]]
    exact s.enough lo p
  · rintro j ⟨⟨q,u1⟩,u2⟩
    have :=s.cap _ q;unfold D at u1 u2;omega
  have d1:=dropOnce lo p
  have d2:=dropOnce lo go
  rw [popfull (P:=P) (by intro i _ u;rw [s.row _ (by omega)];omega)] at d1
  split at d1 <;> split at d2 <;> (repeat' split) <;> omega
#print axioms Seen.high
end
end Interval.Eight.Last

