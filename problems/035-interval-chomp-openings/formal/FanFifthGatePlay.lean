import FanFifthGate
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
variable {F : Board}
theorem Gate.loss (s : Bounds a c k m) (w : Gate a c k m F P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    have go {x y} (px:P x) (py:P y) (b:3*a+(k+m-1)≤x) (d:3*a+(k+m-1)≤y)
        (nd:¬D a c x y) (sy : duo a c P x y (3*a+(k+m-1)) ↔ duo a c P x y (4*a))
        (ev : pop (duo a c P x y) (4*a+1) (4*a+m)%2=0) : Answer a c P x y := by
      have :=w.b _ px
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) px
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      refine ⟨px,⟨py,nd⟩,ih _ (t ▸ dec) ⟨kept s.toSize w.f (by omega) (by omega),
        w.clear,w.one,w.par,?_,fun _ v=>w.b _ v.1.1,ev⟩ rfl⟩
      intro z l
      by_cases h:z=k+m-1
      · subst z;rw [sy];simp [show ¬k+m-1<k+m-2 by omega]
      unfold duo cut D;rw [w.q z l];by_cases b:F z <;> simp [b,h] <;> omega
    have same : P (3*a+(k+m-1)) ↔ P (4*a) := by
      rw [w.q _ (by omega)];simp [show ¬k+m-1<k+m-2 by omega]
    have top (h:P (4*a)) : Answer a c P (4*a) (3*a+(k+m-1)) := by
      refine go h (same.mpr h) (by omega) (by omega) (by unfold D;omega)
        (iff_of_false (fun v=>v.2 (.inl rfl)) (fun v=>v.1.2 (.inl rfl))) ?_
      rw [popEq (Q:=P)];exact w.e
      intro z l u; exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,v,r⟩
    have u:=w.b _ v
    by_cases d:x≤3*a
    · exact w.lowMove s d ⟨v,r⟩
    by_cases b:x=4*a
    · subst x;exact (top v).reject ⟨v,r⟩
    by_cases a₁:x=3*a+(k+m-1)
    · subst x;exact ((top (same.mp v)).flip (by unfold D;omega)).reject ⟨v,r⟩
    by_cases h:x>4*a
    · obtain ⟨y,l,b,q,ne⟩:=popOther (by omega) u v w.e
      have nd:¬D a c x y:=by unfold D;omega
      have :=removeTwo v ⟨q,nd⟩ (by omega) u l b (by omega)
      have :=w.e
      refine (go v q (by omega) (by omega) nd ?_ (by omega)).reject ⟨v,r⟩
      exact ⟨fun z=>⟨⟨same.mp z.1.1,by unfold D;omega⟩,by unfold D;omega⟩,
        fun z=>⟨⟨same.mpr z.1.1,by unfold D;omega⟩,by unfold D;omega⟩⟩
    obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    have :=(w.q z (by omega)).mp v
    by_cases e:z=1
    · subst z
      exact ((w.reply s (by omega:2≤2) (by omega) (w.small s (by omega))).flip (by unfold D;omega)).reject ⟨v,r⟩
    exact (w.reply s (by omega) (by omega) v).reject ⟨v,r⟩

#print axioms Gate.loss
end
end Screen.DuoPass.FanFifth
