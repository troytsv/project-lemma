import NearLineMiddlePassLiveA
namespace NearPass.Wing
open Interval NearRim Band Hall
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem Live.fixed (s : Size a c) (f : Live a c r P)
    (l : 2*a<x) (t : 2*a<y) (g : ¬D a c x (2*a)) (h : ¬D a c y (2*a))
    (e : pairs (duo a c P x y) (2*a+1) (2*a+r))
    (u : pairs (duo a c P x y) (3*a+1) (3*a+r))
    (w : pop (duo a c P x y) (2*a+r) (2*a+(c-2))%2=0) :
    Live a c r (duo a c P x y) := by
  have := s.width;have := s.offset;have := f.odd;have := f.lt
  have m : ∀ z, z<2*a → (duo a c P x y z ↔ P z) :=
    fun _ _=>duoSame (by omega) (by omega) (by omega) (by omega)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),f.pos,f.lt,f.odd,
    fun _ p=>f.zone _ p.1.1,(m _ (by omega)).mpr f.zero,⟨⟨f.origin,g⟩,h⟩,
    fun p=>f.gap p.1.1,(m _ (by omega)).mpr f.last,(m _ (by omega)).mpr f.prev,?_,?_,?_,
    f.bstep.byEq (by omega) (fun _ _ _=>m _ (by omega)),e,u,w⟩
  · unfold above;rw [popEq (Q:=P) (fun _ _ h=>m _ h)];exact f.bb
  · unfold U;rw [popEq (Q:=P) (fun _ _ h=>m _ (by omega))];exact f.left
  obtain ⟨b,g,h,q,o,z⟩ := f.spare
  exact ⟨b,g,h,(m _ (by omega)).mpr q,o,fun _ l t p=>z _ l t p.1.1⟩

theorem Live.cd (s : Size a c) (f : Live a c r P) (p : P x)
    (l : 2*a<x) :
    ∃ y, cut a c P x y ∧ Live a c r (duo a c P x y) := by
  have := s.width;have := s.offset;have := f.lt; have := f.odd
  have b := f.zone _ p
  by_cases j : x<2*a+r
  · obtain ⟨i,g,w,o,u,v,d⟩ := f.cstep.mate p (by omega) j (by omega)
    have t : ∃ y, 2*a<y ∧ y<2*a+r ∧ P y ∧ y≠x ∧ (x=i ∧ y=i+1 ∨ x=i+1 ∧ y=i) := by
      rcases d with rfl|rfl
      · exact ⟨_,by omega,w,v,by omega,.inl ⟨rfl,rfl⟩⟩
      exact ⟨_,by omega,by omega,u,by omega,.inr ⟨rfl,rfl⟩⟩
    obtain ⟨y,h,t,q,n,k⟩ := t
    refine ⟨y,survives q n (by omega),f.fixed s l h (by unfold D;omega) (by unfold D;omega) ?_ ?_ ?_⟩
    · exact f.cstep.drop (i:=i) (by omega) (by
        intro z j l; rw [duoBefore (by omega) (by omega)];apply and_congr_right;intro _;omega) o
    · apply f.dstep.restrict (i:=i+a) (by omega) _ (by omega)
      intro z l r;rw [duoEq];apply and_congr_right;intro _;unfold D;omega
    rw [popEq (Q:=P) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))]
    exact f.even
  by_cases k : x<2*a+(c-2)
  · obtain ⟨y,j',t,q,n⟩ := popOther (by omega) k p f.even
    refine ⟨y,survives q n (by omega),f.fixed s l (by omega) (by unfold D;omega) (by unfold D;omega) ?_ ?_ ?_⟩
    · exact f.cstep.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
    · exact f.dstep.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
    have := duoCount (a:=a) p q n.symm (by omega) k j' t (by omega) c
    have := f.even;omega
  obtain ⟨i,g,w,o,u,v,d⟩ := f.dstep.mate p (by omega) (by omega) (by omega)
  have t : ∃ y, 3*a<y ∧ y<3*a+r ∧ P y ∧ y≠x ∧ (x=i ∧ y=i+1 ∨ x=i+1 ∧ y=i) := by
    rcases d with rfl|rfl
    · exact ⟨_,by omega,w,v,by omega,.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,by omega,by omega,u,by omega,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨y,h,t,q,n,k⟩ := t
  refine ⟨y,survives q n (by omega),f.fixed s l (by omega) (by unfold D;omega) (by unfold D;omega)
    (f.cstep.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))) ?_ ?_⟩
  · exact f.dstep.drop (i:=i) (by omega) (by
      intro z j l; rw [duoBefore (by omega) (by omega)];apply and_congr_right;intro _;omega) o
  rw [popEq (Q:=P) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))]
  exact f.even

end
end NearPass.Wing
