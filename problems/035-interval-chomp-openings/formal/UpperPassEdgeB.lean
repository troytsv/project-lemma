import UpperPassEdge
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

theorem Edge.together (s : Edge a c k m P) (q : ¬alarm a k P) (b : P (a+k)) :
    P (a+k+1) := by
  have := s.s.arith
  apply Classical.byContradiction; intro no
  have z : ¬P (2*a+k+1) := fun t => no (s.legal.2.2 _ t _ (.inr (by omega)) (by unfold D; omega))
  have n : pop P (2*a+k-1) (2*a+k+1)%2≠1 := fun h => q (.inl ⟨b,h⟩)
  apply q; right
  constructor
  · rw [pop,pop,bit0 no,bit1 b,ite_eq_left (by omega : a+k≤a+k),
        pop0 (r:=a+k) (by omega)]
    split <;> omega
  rw [pop,bit0 z]; split <;> omega

theorem Edge.smallB (s : Edge a c k m P) (f : Pass a c) (l : 0<j) (u : j<k)
    (calm : ¬alarm a k P) (early : ¬(P (a+k) ∧ Range k m j)) :
    Win a c (cut a c P (a+j)) := by
  have := s.s.arith
  have z : ∃ i, m<i ∧ i<a-c ∧ j<i ∧ Fans.low a i P%2=0 ∧ (i≥j+m ∨ (j+m-i)%2=0) := by
    by_cases o : j%2=1
    · exact ⟨k,by omega,by omega,u,by rw [lowFull s.pre]; omega,by omega⟩
    by_cases b : P (a+k)
    · have n := mt (And.intro b) early
      unfold Range at n
      exact ⟨k+2,by omega,by omega,by omega,by
        rw [lowFull (by
          intro t h
          rcases (show t<k ∨ t=k ∨ t=k+1 by omega) with e|rfl|rfl
          · exact s.pre _ e
          · exact b
          rw [←Nat.add_assoc]; exact s.together calm b)]
        omega,by omega⟩
    have d := mt s.blocks.1.mp b
    exact ⟨k+1,by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨i,d,v,q,b,h⟩ := z
  apply Play.pick (x:=i) ⟨s.allA _ v,by unfold D; omega⟩
  change Lose a c (duo a c P (a+j) i)
  rw [swapped]
  refine oneAB f s.toBase d v b ?_ l q (s.pre _ u)
  rw [popfull (by
    intro t x y
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤t by omega)
    exact s.wide _ (by omega))]
  omega

theorem Edge.take (s : Edge a c k m P) (l : a+k≤x)
    (v : x<2*a ∨ 2*a+k-1≤x) : Edge a c k m (cut a c P x) := by
  have := s.s.arith
  exact ⟨⟨s.s,s.legal.cutAt (by omega),fun t h => ⟨s.allA t h,by unfold D; omega⟩,
    ⟨s.tail,by unfold D; omega⟩,fun t h => ⟨s.allB t h,by unfold D; omega⟩,
    fun t h => ⟨s.allC t h,by unfold D; omega⟩⟩,
    fun i u => ⟨s.pre i u,by unfold D; omega⟩,fun i u => ⟨s.wide i u,by unfold D; omega⟩⟩

theorem Edge.hole (s : Edge a c k m P) (b : P (a+k)) (v : Range k m e) :
    Shield a c k m e (cut a c P (a+e)) := by
  have := s.s.arith
  obtain ⟨_,_,_⟩ := ‹Range k m e›
  refine ⟨⟨s.s,s.legal.cutAt (by omega),fun t h => ⟨s.allA t h,by unfold D; omega⟩,
    ⟨s.tail,by unfold D; omega⟩,fun t h => ⟨s.allB t h,by unfold D; omega⟩,
    fun t h => ⟨s.allC t h,by unfold D; omega⟩⟩,⟨by omega,by omega,by omega⟩,?_,
    fun i u => ⟨s.wide i (by omega),by unfold D; omega⟩⟩
  intro t u
  have p : P (a+t) := by
    rcases Nat.eq_or_lt_of_le u with rfl|h
    · exact b
    exact s.pre t h
  rw [cut,and_iff_right p]
  unfold D; omega

theorem Base.whole (s : Base a c k m P) : Whole a c P := by
  have := s.s.arith
  exact fun i h => s.allB i (by omega)

theorem High.cut (s : Frame a c k m) (h : High a c P) (l : a≤x)
    (u : x≤a+k+4 ∨ 2*a-1≤x) : High a c (Interval.cut a c P x) := by
  have := s.arith
  intro i x y; rw [Hcut s l x y]
  exact ⟨h _ x y,by omega⟩

theorem Shield.alt (f : Pass a c) (s : Shield a c k m e P) (h : neat c (H a c P))
    (b : P (2*a-1) ↔ Bcount a P%2=0) : Win a c P := by
  have := s.s.arith
  by_cases w : P (2*a-1)
  · exact .pick w (boundLoss f ⟨s.take (by omega) (.inl (by omega)),fun t => t.2 (.inl rfl),
      by rw [Bsame (by omega)]; exact b.mp w,Cap.central s.s (by omega) (.inr (by omega)) (.inl h)⟩)
  apply Play.pick (x:=a) (s.allB 0 (by omega))
  have n := mt b.mpr w
  refine f.four (s.legal.cutAt (by omega)) ⟨s.tail,by unfold D; omega⟩ ?_ (fun q => q.2 (.inl rfl)) ?_ ?_ ?_ ?_
  · intro t u; exact ⟨s.allA t u,by unfold D; omega⟩
  · intro t q; have := s.stops w q.1; have := s.zone.2.1
    have d := q.2; unfold D at d; have : t≠2*a-1 := fun e => w (e ▸ q.1)
    omega
  · change Bcount a (cut a c P a)%2=0
    have := Bdrop (a:=a) (c:=c) (Nat.le_refl _) (by omega) (s.allB 0 (by omega))
    omega
  · intro i l r o
    exact iff_of_true ⟨s.allB i (by omega),by unfold D; omega⟩ ⟨s.allB (i+1) (by omega),by unfold D; omega⟩
  exact highEq s.s (P:=P) (Q:=cut a c P a) (by intro i l r; rw [Hcut s.s (by omega) l r,and_iff_left (by omega : a≠2*a+1-c+i)]) (.inl h.1)

end
end UpperPass
