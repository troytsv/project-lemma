import FanFifthTilesLand
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
variable {t : Nat}
def struck (k j t : Nat) : Board:=fun z=>z=4 ∨ z=j ∨ z=k+t

theorem tileReply (s : Bounds a c k m) (d : Match m j t) (u:t<m-2)
    (w : MidBase a c k m 4 (struck k j t) P) (b : ∀ z, P z → z<4*a+4) (l:2≤x) (h:x≤3) :
    Answer a c P (3*a+x) (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=d.range
  have small (z) (v:z≤3) := (w.q z (by omega)).mpr (.inl ⟨by unfold struck;omega,by omega⟩)
  refine ⟨small x h,⟨small 1 (by omega),by unfold D;omega⟩,
    tilesBoard s d (kept s.toSize w.f (by omega) (by omega)) l h ?_ ?_⟩
  · intro z v;unfold duo cut D;rw [w.q z v];unfold struck
    by_cases g:P (4*a) <;> simp [g] <;> omega
  intro z v;have :=b z v.1.1;have u:=v.2;unfold D at u;omega

theorem locked (s : Bounds a c k m) (d : Match m j t) (u:t<m-2)
    (w : MidBase a c k m 4 (struck k j t) P) (b : ∀ z, P z → z<4*a+4) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=d.range
  induction e : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    have go {x y} (px:P x) (py:P y) (l:3*a+(k+m-1)≤x) (e₁:3*a+(k+m-1)≤y)
        (nd:¬D a c x y) (sy : duo a c P x y (3*a+(k+m-1)) ↔ duo a c P x y (4*a))
        (ev : pop (duo a c P x y) (4*a+1) (4*a+4)%2=0) : Answer a c P x y := by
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
    · subst z;exact ((tileReply s d u w b (x:=2) (by omega) (by omega)).flip
        (by unfold D;omega)).reject ⟨v,r⟩
    by_cases e:z≤3
    · exact (tileReply s d u w b (by omega) e).reject ⟨v,r⟩
    by_cases y:z=k+m-2
    · subst z
      exact ((w.pivot (j:=m) s (by omega) (by omega)
        ((w.q _ (by omega)).mpr (.inl ⟨w.none _ (by omega) (by omega),by omega⟩))
        (by intros;omega)).flip (by unfold D;omega)).reject ⟨v,r⟩
    exact (w.pivot s (by omega) (by omega) v
      (fun _ h _ f=>by have :=b _ f;omega)).reject ⟨v,r⟩

#print axioms locked
end
end Screen.DuoPass.FanFifth
