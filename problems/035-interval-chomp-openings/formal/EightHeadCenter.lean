import EightHeadTips
namespace Interval.Eight.Head
open MiddlePass
open Rim hiding ground
noncomputable section
variable {a b i j x y z r : Nat} {P : Board}
set_option maxHeartbeats 1400000

variable (s:EightHeadCore.Range a 8) (h:Tips a b P)
include s h

theorem Tips.low (t:x<a-14) : ¬Loss a 8 off (cut a 8 P x) := by
  have :=s.width;have :=h.l
  by_cases l:x≤b
  · have u:∀ z,a≤z → cut a 8 P x z → z=a+(a-7)+b := by
      intro z v q;have :=h.span z q.1;have e:=q.2;unfold D at e;omega
    have v:centered a 8 (b+1) (cut a 8 P x):=by
      intro z q;unfold D;by_cases d:z<a
      · exact .inl d
      have :=u z (by omega) q;omega
    have p:cut a 8 P x (a+(a-7)+b):=⟨h.far,by unfold D;omega⟩
    intro w
    have e:=((center (by omega) (.inl (by omega)) (h.field.cutAt (Nat.zero_le _)) v).mp w).2
    unfold above at e
    rw [popSingle (by omega) (by omega) p (fun z i _ q=>u z i q)] at e
    omega
  have u:∀ z,a≤z → cut a 8 P x z → z=a+b := by
    intro z v q;have :=h.span z q.1;have e:=q.2;unfold D at e;omega
  have v:nested a 8 (cut a 8 P x):=by
    intro z q;by_cases d:z<a
    · omega
    have :=u z (by omega) q;omega
  have p:cut a 8 P x (a+b):=⟨h.near,by unfold D;omega⟩
  intro w
  have e:=((EightHeadCore.nest s (h.field.cutAt (Nat.zero_le _)) v).mp w).2
  unfold above at e
  rw [popSingle (by omega) (by omega) p (fun z i _ q=>u z i q)] at e
  omega

theorem Tips.top (l:a-7≤x) (u:x≤a-7+b ∨ x=a+(a-7)+b) : ¬Loss a 8 off (cut a 8 P x) := by
  have :=s.width;have :=h.l
  have cap:∀ z,cut a 8 P x z → z=a+b ∨ (a+(a-15)≤z ∧ z<a+(a-7)) ∨ z<a:=by
    intro z p;have :=h.span z p.1;have d:=p.2;unfold D at d;omega
  have v:nested a 8 (cut a 8 P x):=by intro z p;have :=cap z p;omega
  intro w
  have e:=((EightHeadCore.nest s (h.field.cutAt (Nat.zero_le _)) v).mp w).2
  have q:cut a 8 P x (a+b):=⟨h.near,by unfold D;omega⟩
  unfold above at e
  rw [Rim.popAdd _ (j:=a+(a-15)) (by omega) (by omega),
    popSingle (by omega) (by omega) q (by intro z i u p;have :=cap z p;omega),
    Rim.popAdd _ (j:=a+(a-7)) (by omega) (by omega),
    pop0 (l:=a+(a-7)) (by intro z i u p;have :=cap z p;omega),Nat.add_zero,
    popEq (Q:=P) (by intro z l u;exact and_iff_left (by unfold D;omega))] at e
  have :=h.mid;omega

theorem Tips.base : ¬Loss a 8 off (cut a 8 P (a+b)) := by
  have :=s.width;have :=h.l
  have p:P (b+1):=h.field.2.2 _ h.far _ (.inl (by omega)) (by unfold D;omega)
  have q:cut a 8 P (a+b) (b+1):=⟨p,by unfold D;omega⟩
  let R:=duo a 8 P (a+b) (b+1)
  have cap (z) (r:R z):z<a:=by
    have :=h.span z r.1.1;have d:=r.1.2;have e:=r.2;unfold D at d e;omega
  intro w
  refine (recursion.mp w).2 ⟨_,q,(EightHeadCore.nest s
    ((h.field.cutAt (Nat.zero_le _)).cutAt (Nat.zero_le _))
    (fun z r=>by have :=cap z r;omega)).mpr ⟨?_,?_⟩⟩
  · have t:=ground_one (by omega:b+1<a) q 8
    rw [ground_zero (x:=a+b) (by omega)] at t
    have :=h.n;omega
  unfold above;rw [pop0 (by intro z l u r;have :=cap z r;omega)]

theorem Tips.loss : Loss a 8 off P := by
  have :=s.width
  induction k:count P (2*a) using Nat.strongRecOn generalizing P with
  | ind k ih =>
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,w⟩
    have :=h.l
    have pair (r:∃ y,cut a 8 P x y ∧ Tips a b (duo a 8 P x y)) :False:=by
      obtain ⟨y,q,t⟩:=r
      have :=h.span x p;have :=h.span y q.1
      have v:=Nat.lt_trans (dropSize a 8 q (2*a) (by omega)) (k ▸ dropSize a 8 p (2*a) (by omega))
      exact (recursion.mp w).2 ⟨_,q,ih _ v t rfl⟩
    rcases h.span x p with l|l|⟨l,u⟩|l
    · have d:=h.field.1 _ p;unfold Rim.first hole at d
      by_cases low:x<a-14
      · exact h.low s low w
      by_cases j:x≤a-7+b
      · exact h.top s (by omega) (.inl j) w
      exact pair (h.together s p (by omega) l)
    · subst x;exact h.base s w
    · exact pair (h.identical s p l u)
    exact h.top s (by omega) (.inr l) w

#print axioms Tips.loss
end
end Interval.Eight.Head
