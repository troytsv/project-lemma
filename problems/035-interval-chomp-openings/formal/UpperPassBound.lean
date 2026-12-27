import UpperPassMirror
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

theorem Shield.whole (s : Shield a c k m e P) : Whole a c P := by
  have := s.s.arith
  exact fun i h => s.allB i (by omega)

theorem win0 (f : Pass a c) (s : Shield a c k m e P) (w : ¬P (2*a-1))
    (b : Bcount a P%2=0) (g : Cap c (H a c P)) :
    Win a c (cut a c P a) := by
  have := s.s.arith
  obtain ⟨_,_,_⟩ := s.zone
  have alt : highPairs c (H a c P) ∨ ∃ v, 1≤v ∧ v<c-2 ∧ H a c P v ∧ aligned c (remove (H a c P) v) := by
    rcases g with h|h|⟨r,z,b,d,t,q,y,_⟩
    · exact .inl (.inl h.1)
    · exact .inl (.inr (.inl h))
    exact .inr ⟨r,by omega,t,q,y⟩
  rcases alt with h|⟨v,u,t,q,r⟩
  · have p := s.allB m (by omega)
    exact .pick ⟨p,by unfold D; omega⟩ (toFour f s.toBase w s.whole (by omega) (by omega) p
      (.inl (by omega)) b (highEq s.s (P:=P)
        (by intro i l r; rw [Hcut s.s (by omega) l r,and_iff_left (by omega : a+m≠2*a+1-c+i)]) h))
  let j := k+4+v
  have y : a+j=2*a+1-c+v := by unfold j; omega
  have p : P (a+j) := y.symm ▸ q
  apply Play.pick ⟨p,by unfold D; omega⟩
  apply toFour f s.toBase w s.whole (by omega) (by omega) p (.inr ?_) b
  · rw [y]
    left
    intro i l e o
    rw [Hcut s.s (by omega) (by omega) e,Hcut s.s (by omega) (by omega) (by omega)]
    have h := r i l e o
    unfold remove at h
    rw [show (2*a+1-c+v≠2*a+1-c+i) ↔ i≠v by omega,show (2*a+1-c+v≠2*a+1-c+(i+1)) ↔ i+1≠v by omega]
    exact h
  intro t h
  left; have := s.stops w h; omega

theorem Bound.reply (f : Pass a c) (g : Bound a c k m e P) (q : P x) (l : a+k<x) (u : x<2*a-1)
    (ih : ∀ y, cut a c P x y → Bound a c k m e (duo a c P x y) → Lose a c (duo a c P x y)) :
    Win a c (cut a c P x) := by
  obtain ⟨s,w,b,h⟩ := g
  have := s.s.arith
  obtain ⟨_,_,_⟩ := s.zone
  rcases afterB s.s h q l u with r|⟨j,d,v,p,t⟩
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤x by omega)
    apply Play.pick (x:=a) ⟨s.allB 0 (by omega),by unfold D; omega⟩
    change Lose a c (duo a c P (a+i) a)
    rw [swapped]
    exact toFour f s.toBase w s.whole (by omega) (by omega) q
      (.inr (by intro t h; left; have := s.stops w h; omega)) b r
  refine .pick p (ih _ p ⟨(s.take l (.inl (by omega))).take (by omega) (.inl (by omega)),
    fun h => w h.1.1,?_,capCut s.s d t⟩)
  unfold H at p
  have := Bdrop (c:=c) (by omega) u q
  have := Bdrop (a:=a) (c:=c) (by omega) (by omega) p
  unfold duo; omega

theorem boundLoss (f : Pass a c) (g : Bound a c k m e P) : Lose a c P := by
  induction v : count P (4*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    have s := g.1
    have w := g.2.1
    have := s.s.arith
    obtain ⟨_,_,_⟩ := s.zone
    refine .all s.toBase.safe ?_
    intro x p
    have roof := s.stops w p
    rcases s.legal.1 x p with lo|lt
    · exact replyA f s.toBase (capReady s.s w g.2.2.2) s.calm lo
    by_cases h : x=a-1
    · subst x; exact tailOut f s.toBase
    by_cases t : x=a
    · subst x; exact win0 f s w g.2.2.1 g.2.2.2
    by_cases high : 2*a≤x
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le high
      exact s.earlyC f (by omega)
    by_cases low : x≤a+k
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show a≤x by omega)
      exact s.earlyB f (by omega) (by omega) p
    refine Bound.reply f g p (by omega) (by
      have : x≠2*a-1 := fun e => w (e ▸ p)
      omega) ?_
    intro y q d
    have := s.stops w q.1
    exact ih _ (Nat.lt_trans (dropSize a c q (4*a) (by omega))
      (v ▸ dropSize a c p (4*a) (by omega))) d rfl

#print axioms boundLoss

end
end UpperPass
