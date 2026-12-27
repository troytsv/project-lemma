import ForkDryFanRead
namespace Screen.DuoPass.FanFifth.WideSplit
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y b t : Nat} {P Q F : Board}
open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass

def Match4 (m j t : Nat) :=
  ∃ b, 4≤b ∧ b≤m-2 ∧ b%2=0 ∧
    (j=b-1 ∧ t=b ∨ j=b ∧ t=b ∨ j=b ∧ t=b-1)

theorem Match4.range (d : Match4 m j t) :
    3≤j ∧ j≤m-2 ∧ 3≤t ∧ t≤m-2 ∧ t≤j+1 := by
  obtain ⟨b,h⟩:=d;omega

theorem land (s : Bounds a c k m) (d : Match4 m j t) (h:4≤j)
    (f:Room a c (3*a) P)
    (q : ∀ z,z<a → (P (3*a+z) ↔ z≠1 ∧ z≠2 ∧ z≠3 ∧ z≠j ∧
       ((z≠k+t ∧ z<k+m-1) ∨ z=k+m-1 ∧ P (4*a))))
    (cap : ∀ z, P z → z≤4*a) : Loss a c off P := by
  obtain ⟨b,l,u,o,w⟩:=d
  refine readBare (F:=fun z=>z=2 ∨ z=3 ∨ z=j) (t:=t) s f l u o (by omega)
    (by intro z f;omega) ?_ ?_ cap
  · rw [CrestPass.countThree (i:=2) (j:=3) (x:=j) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by intros;rfl)]
  intro z h;rw [q z h];by_cases b:P (4*a) <;> simp [b] <;> omega
def struck (k j t : Nat) : Board:=fun z=>z=3 ∨ z=j ∨ z=k+t

theorem tileReply (s : Bounds a c k m) (d : Match4 m j t) (hj:4≤j) (u:t<m-2)
    (w : MidBase a c k m 3 (struck k j t) P) (b : ∀ z, P z → z<4*a+3) (l:2≤x) (h:x≤2) :
    Answer a c P (3*a+x) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=d.range
  have small (z) (v:z≤2) := (w.q z (by omega)).mpr (.inl ⟨by unfold struck;omega,by omega⟩)
  have ex:x=2:=by omega
  subst x
  refine ⟨small 2 h,⟨small 1 (by omega),by unfold D;omega⟩,
    land s d hj (kept s.toSize w.f (by omega) (by omega)) ?_ ?_⟩
  · intro z v;unfold duo cut D;rw [w.q z v];unfold struck
    by_cases g:P (4*a) <;> simp [g] <;> omega
  intro z v;have :=b z v.1.1;have u:=v.2;unfold D at u;omega

theorem locked (s : Bounds a c k m) (d : Match4 m j t) (hj:4≤j) (u:t<m-2)
    (w : MidBase a c k m 3 (struck k j t) P) (b : ∀ z, P z → z<4*a+3) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=d.range
  induction e : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    have go {x y} (px:P x) (py:P y) (l:3*a+(k+m-1)≤x) (e₁:3*a+(k+m-1)≤y)
        (nd:¬D a c x y) (sy : duo a c P x y (3*a+(k+m-1)) ↔ duo a c P x y (4*a))
        (ev : pop (duo a c P x y) (4*a+1) (4*a+3)%2=0) : Answer a c P x y := by
      have :=b _ px
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) px
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      refine ⟨px,⟨py,nd⟩,ih _ (e ▸ dec) ⟨kept s.toSize w.f (by omega) (by omega),
        w.lo,w.hi,w.clear,w.none,w.par,?_,fun _ v=>w.b _ v.1.1,ev⟩ (fun _ v=>b _ v.1.1) rfl⟩
      intro z v
      by_cases h:z=k+m-1
      · subst z;rw [sy];simp [show ¬k+m-1<k+m-2 by omega,show k+m-1≠k+m-2 by omega]
      unfold duo cut D;rw [w.q z v];unfold struck
      by_cases b:P (4*a) <;> simp [b,h] <;> omega
    have same : P (3*a+(k+m-1)) ↔ P (4*a) := by
      rw [w.q _ (by omega)];simp [show ¬k+m-1<k+m-2 by omega,show k+m-1≠k+m-2 by omega]
    have top (h:P (4*a)) : Answer a c P (4*a) (3*a+(k+m-1)) := by
      refine go h (same.mpr h) (by omega) (by omega) (by unfold D;omega)
        (iff_of_false (fun v=>v.2 (.inl rfl)) (fun v=>v.1.2 (.inl rfl))) ?_
      rw [popEq (Q:=P)];exact w.e
      intro z l u; exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,v,r⟩
    have small (z) (l:z≤2) := (w.q z (by omega)).mpr (.inl ⟨w.clear _ l,by omega⟩)
    by_cases l:x≤3*a
    · exact Narrow.allLow s w.f (small 0 (by omega)) (small 1 (by omega))
        ((w.q _ (by omega)).mpr (.inl ⟨w.none _ (by omega) (by omega),by omega⟩)) x l ⟨v,r⟩
    by_cases l:x=4*a
    · subst x;exact (top v).reject ⟨v,r⟩
    by_cases a₁:x=3*a+(k+m-1)
    · subst x;exact ((top (same.mp v)).flip (by unfold D;omega)).reject ⟨v,r⟩
    by_cases h:x>4*a
    · obtain ⟨y,p,q,z,ne⟩:=popOther (by omega) (b _ v) v w.e
      have nd:¬D a c x y:=by unfold D;omega
      have :=removeTwo v ⟨z,nd⟩ (by omega) (b _ v) p q (by omega)
      have :=w.e
      refine (go v z (by omega) (by omega) nd ?_ (by omega)).reject ⟨v,r⟩
      exact ⟨fun h=>⟨⟨same.mp h.1.1,by unfold D;omega⟩,by unfold D;omega⟩,
        fun h=>⟨⟨same.mpr h.1.1,by unfold D;omega⟩,by unfold D;omega⟩⟩
    obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    have z₀:=(w.q z (by omega)).mp v
    unfold struck at z₀
    by_cases e:z=1
    · subst z;exact ((tileReply s d hj u w b (x:=2) (by omega) (by omega)).flip
        (by unfold D;omega)).reject ⟨v,r⟩
    by_cases e:z≤2
    · exact (tileReply s d hj u w b (by omega) e).reject ⟨v,r⟩
    by_cases y:z=k+m-2
    · subst z
      exact ((w.pivot (j:=m) s (by omega) (by omega)
        ((w.q _ (by omega)).mpr (.inl ⟨w.none _ (by omega) (by omega),by omega⟩))
        (by intros;omega)).flip (by unfold D;omega)).reject ⟨v,r⟩
    exact (w.pivot s (by omega) (by omega) v
      (fun _ h _ f=>by have :=b _ f;omega)).reject ⟨v,r⟩

#print axioms locked

end
end Screen.DuoPass.FanFifth.WideSplit

