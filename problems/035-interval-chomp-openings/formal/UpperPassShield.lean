import UpperPassBound
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

def rowD (a : Nat) (P : Board) := pop P (3*a) (4*a)

theorem High.aligned (s : Frame a c k m) (h : High a c P) : Fans.aligned c (H a c P) := by
  have := s.arith
  intro i l r e
  exact iff_of_true (h _ (by omega) r) (h _ (by omega) (by omega))

theorem High.cap (s : Frame a c k m) (h : High a c P) : Cap c (H a c P) := by
  have := s.arith
  exact .inl ⟨h.aligned s,fun _ _ => h _ (by omega) (by omega)⟩

theorem Shield.main (f : Pass a c) (s : Shield a c k m e P) (w : P (2*a-1))
    (h : High a c P) (b : Bcount a P%2=1) (even : rowD a P%2=0) : Lose a c P := by
  induction v : rowD a P using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    have := s.s.arith
    obtain ⟨_,_,_⟩ := s.zone
    refine .all s.toBase.safe ?_
    intro x p
    rcases s.legal.1 x p with lo|lt
    · exact replyA f s.toBase (h.ready s.s) s.calm lo
    by_cases t : x=a-1
    · subst x; exact tailOut f s.toBase
    by_cases t0 : x=a
    · subst x; exact zeroB f s.toBase w
    by_cases high : 2*a≤x
    · rcases s.roof p with l|⟨l,u⟩
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le high
        exact s.earlyC f (by omega)
      unfold rowD at even v
      obtain ⟨y,d,r,q,n⟩ := popOther (show 3*a≤x by omega) (show x<4*a by omega) p even
      have q' := survives (a:=a) (c:=c) q n (by omega)
      have z := dPop (a:=a) (c:=c) (by omega) (show 3*a≤x by omega) (show x<4*a by omega) p
      have z' := dPop (a:=a) (c:=c) (by omega) d r q'
      refine .pick q' (ih (rowD a (duo a c P x y)) (by unfold rowD duo; omega)
        ((s.take (by omega) (.inr (by omega))).take (by omega) (.inr d))
        ⟨⟨w,by unfold D; omega⟩,by unfold D; omega⟩ ?_ ?_ (by unfold rowD; omega) rfl)
      · intro i u v
        exact ⟨⟨h i u v,by unfold D; omega⟩,by unfold D; omega⟩
      rw [Bsame (by omega),Bsame (by omega)]; exact b
    by_cases low : x≤a+k
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show a≤x by omega)
      exact s.earlyB f (by omega) (by omega) p
    have cap := h.cap s.s
    by_cases lastB : x=2*a-1
    · subst x
      apply Play.pick (x:=a) ⟨s.allB 0 (by omega),by unfold D; omega⟩
      change Lose a c (duo a c P (2*a-1) a)
      rw [swapped,show 2*a-1=a+(a-1) by omega]
      have wh : Whole a c P := s.whole
      have q : P (a+(a-1)) := by rwa [show a+(a-1)=2*a-1 by omega]
      refine f.four (twoLegal s.legal ..) ⟨⟨s.tail,?_⟩,?_⟩ ?_ (fun h => h.1.2 (.inl rfl)) ?_ ?_ ?_ ?_
      all_goals try unfold D; omega
      · intro t u; exact ⟨⟨s.allA t u,by unfold D; omega⟩,by unfold D; omega⟩
      · intro t c'
        have h := ((duo_eq ..).mp c').2; unfold Gone D at h
        have := s.roof c'.1.1; omega
      · change Bcount a (duo a c P a (a+(a-1)))%2=0
        unfold duo; rw [Bsame (by omega)]
        have := Bdrop (a:=a) (c:=c) (Nat.le_refl _) (by omega) (s.allB 0 (by omega))
        omega
      · intro t u v o
        rw [duo_eq,duo_eq,and_iff_right (wh _ (by omega)),Nat.add_assoc a t 1,and_iff_right (wh _ (by omega))]
        unfold Gone D; omega
      exact highEq s.s (P:=P) (by
        intro i u v; unfold H; exact ⟨fun h => ⟨⟨h,by unfold D; omega⟩,by unfold D; omega⟩,fun h => h.1.1⟩)
        (.inl (h.aligned s.s))
    by_cases mid : x≤a+k+4
    · have := Bdrop (c:=c) (show a≤x by omega) (by omega) p
      refine .pick ⟨w,by unfold D; omega⟩ (boundLoss f (e:=e) (m:=m) (k:=k) ⟨
        (s.take (by omega) (.inl (by omega))).take (by omega) (.inl (by omega)),fun t => t.2 (.inl rfl),
        by rw [Bsame (by omega)]; omega,
        Cap.central s.s (by omega) (.inr (by omega)) (Cap.central s.s (by omega) (.inl mid) cap)⟩)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a+1-c≤x by omega)
    exact lastHigh f s.toBase w h (by omega) (by omega)

end
end UpperPass
