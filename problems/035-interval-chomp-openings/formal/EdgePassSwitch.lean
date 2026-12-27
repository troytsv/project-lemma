import EdgePassSets
namespace EdgePass
open Interval Rim
noncomputable section
variable {a c x y : Nat} {P : Board}

def far (a c x : Nat) := 2*a+c+1≤x ∧ x<3*a+4-2*c
def fCount (a c : Nat) (P : Board) := pop P (2*a+c+1) (3*a+4-2*c)
structure Switch (a c : Nat) (P : Board) : Prop extends Frame a c P where
  zone : ∀ x, P x → plain a c x ∨ x=a+c+1 ∨ Jay a c x ∨ far a c x
  last : P (a+c+1)
  j : jCount a c P%2=1
  f : fCount a c P%2=0

theorem shortSix (s : Size a c) (u : Frame a c P) (z : ∀ x, P x → plain a c x ∨ Jay a c x)
    (j : jCount a c P%2=0) : Good a c P := by
  have := s.width; have := s.offset
  have h : hCount a c P=0 := by
    apply pop0; intro y i k t; have b := z _ t; unfold plain Jay at b; omega
  apply six s
  refine ⟨⟨u,fun x p => (z x p).imp_right Or.inl,?_⟩,j,by rw [h]⟩
  intro _ y _ _ k t; exact False.elim (popVoid h k.1 k.2 t)

theorem switchPair (s : Size a c) (u : Switch a c P) (l : c+2≤x) (r : x<a+4-2*c)
    (p : P x) (q : P (c+1)) : Good a c (duo a c P x (c+1)) := by
  have := s.width; have := s.offset
  have b := survives (a:=a) (c:=c) (x:=x) q (by omega) (by omega)
  refine shortSix s (u.toFrame.two s (.inl ⟨⟨by omega,r⟩,⟨by omega,by omega⟩⟩) p b) ?_ ?_
  · intro y t
    rcases u.zone y t.1.1 with d|d|d|d
    · exact .inl d
    · exact False.elim (t.2 (by unfold D; omega))
    · exact .inr d
    unfold far at d; exact False.elim (t.2 (by unfold D; omega))
  unfold duo; rw [jayClear s (by omega)]

theorem switchLast (s : Size a c) (u : Switch a c P) (l : Jay a c x)
    (p : P x) : Good a c (duo a c P x (a+c+1)) := by
  have := s.width; have := s.offset
  obtain ⟨i,k⟩ := l
  have v := u.j
  have w : jCount a c (cut a c P x)+1=jCount a c P := dPop (by omega) i k p
  refine shortSix s ((u.toFrame.stay s (by omega)).stay s (by omega)) ?_ ?_
  · intro y t
    rcases u.zone y t.1.1 with d|d|d|d
    · exact .inl d
    · exact False.elim (t.2 (by unfold D; omega))
    · exact .inr d
    unfold far at d; exact False.elim (t.2 (by unfold D; omega))
  unfold duo; rw [jayStay s (by omega) (by unfold Jay; omega)]; omega

theorem switch (s : Size a c) (u : Switch a c P) : Good a c P := by
  have := s.width; have := s.offset
  apply strategy _ _ (show bounded P from ⟨3*a,by intro x p; have t:=u.zone x p; unfold plain Jay far at t; omega⟩) u
  intro Q v
  refine ⟨v.toFrame.safe s,?_⟩
  intro x p
  have j := v.j
  obtain ⟨d,g⟩ := jayO s v.shut (by omega)
  rcases v.zone x p with z|z|z|z
  · by_cases k : pin a x
    · exact v.toFrame.pinExit s p k
    unfold pin at k; unfold plain at z
    by_cases i : x<c+1
    · apply v.toFrame.ordinary s (by omega) i p
      intro y t
      rcases v.zone y t.1.1 with m|m|m|m
      · exact m
      · exact False.elim (t.1.2 (by unfold D; omega))
      · unfold Jay at m; exact False.elim (t.1.2 (by unfold D; omega))
      unfold far at m; exact False.elim (t.1.2 (by unfold D; omega))
    by_cases b : x=c+1
    · subst x; apply solved g (by unfold D; omega)
      rw [swapped]; exact switchPair s v (by omega) (by omega) g d
    by_cases r : x<a+4-2*c
    · exact solved d (by unfold D; omega) (switchPair s v (by omega) r p d)
    have q := survives (a:=a) (c:=c) (x:=x) d (by omega) (by omega)
    refine .inr ⟨_,q,.inr (v.toFrame.returnB s (by omega) (by omega) p ⟨by omega,by omega⟩ q ?_)⟩
    intro y t
    rcases v.zone y t.1.1 with m|m|m|m
    · exact m
    · exact False.elim (t.2 (by unfold D; omega))
    · unfold Jay at m; exact False.elim (t.2 (by unfold D; omega))
    unfold far at m; exact False.elim (t.2 (by unfold D; omega))
  · subst x
    obtain ⟨y,l,r,t⟩ := popPoint (show jCount a c Q≠0 by omega)
    apply solved t (by unfold D; omega)
    rw [swapped]; exact switchLast s v ⟨l,r⟩ t
  · exact solved v.last (by unfold Jay at z; unfold D; omega) (switchLast s v z p)
  obtain ⟨l,r⟩ := z
  have f := v.f
  have w : fCount a c (cut a c Q x)+1=fCount a c Q := dPop (by omega) l r p
  obtain ⟨y,l',r',t⟩ := popPoint (show fCount a c (cut a c Q x)≠0 by omega)
  have w' : fCount a c (cut a c (cut a c Q x) y)+1=fCount a c (cut a c Q x) := dPop (by omega) l' r' t
  refine .inr ⟨_,t,.inl ⟨(v.toFrame.stay s (by omega)).stay s (by omega),fun _ b => v.zone _ b.1.1,?_,?_,by omega⟩⟩
  · exact survives (survives v.last (by omega) (by omega)) (by omega) (by omega)
  rw [jayStay s (by omega) (by unfold Jay; omega),jayStay s (by omega) (by unfold Jay; omega)]
  exact j

#print axioms switch
end
end EdgePass
