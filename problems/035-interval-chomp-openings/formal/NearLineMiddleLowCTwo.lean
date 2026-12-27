import NearLineMiddleLowCEmpty
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


structure Two (a c x : Nat) (P : Board) : Prop where
  twin : Twin a c 2 P
  even : above a P%2=0
  b2 : P (a+2)
  last : P (2*a-1)
  hh : H a c P 2%2=0
  le : 3≤x
  hi : x≤c-2
  guard : H a c P x=1
  start : U a P x%2=0

def Twice (a c : Nat) (P : Board) := ∃ x, Two a c x P

theorem Two.full (u : Two a c x P) : ∀ j, a≤j → j<a+3 → P j := by
  intro i l r
  have m : i=a ∨ i=a+1 ∨ i=a+2 := by omega
  rcases m with rfl|rfl|rfl
  · exact u.twin.2.1
  · exact u.twin.2.2.1
  exact u.b2

theorem Two.extra (u : Two a c x P) : ∃ i, 3≤i ∧ i<x ∧ P (a+i) := by
  have d := u.start; unfold U at d
  rw [Gap.add _ (j:=a+3) (by omega) (by have := u.le; omega),
    popfull u.full] at d
  obtain ⟨i,l,r,p⟩ := popPoint (show pop P (a+3) (a+x)≠0 by omega)
  exact ⟨i-a,by omega,by omega,by rwa [Nat.add_sub_of_le (by omega : a≤i)]⟩

theorem Two.free (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Two a c x P) : AFree a c P := by
  have := s.width; have := s.offset
  apply aQuiet s ll hl u.twin.1 u.twin.2.1
  intro i _ h _
  by_cases j : 2<i
  · right; rw [twinC s (by decide) (by decide) u.twin j]
  have y : H a c P 2≠0 := fun t => popVoid t (by unfold k; omega) (by omega) u.last
  have v := u.hh; unfold H at h v y
  rw [Gap.add _ (j:=a+k a c+2) (by omega) (by unfold k; omega)] at h
  omega

theorem Two.recur (s : Size a c) (u : Two a c x P)
    (l : 3≤i) (r : i<a-1) (p : P (a+i)) (d : 3≤j) (e : j<a-1)
    (q : P (a+j)) (ne : i≠j)
    (first : (i<x ∧ j<x) ∨ (x≤i ∧ x≤j))
    (last : (i<k a c+2 ∧ j<k a c+2) ∨ (k a c+2≤i ∧ k a c+2≤j)) :
    Answer a c (Twice a c) (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := u.hi; have := u.le
  obtain ⟨t,n⟩ := twinPair s (by omega) u.twin u.even (by omega) (by omega)
    (by omega) (by omega) ne p q
  have guard : H a c (duo a c P (a+i) (a+j)) x=1 := by
    unfold H
    rw [show pop (duo a c P (a+i) (a+j)) (a+k a c+x) (2*a)=H a c P x by
      apply popEq; intro z b v
      rw [duoBefore (by omega) (by omega)]
      apply and_iff_left_of_imp; intro m
      have := oneAt u.last (l:=a+k a c+x) (r:=2*a) (by unfold k; omega) (by omega) b v u.guard m
      omega,u.guard]
  refine returnB s q (by omega) (by omega) ne ⟨x,t,n,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.b2,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.last,
    ?_,u.le,u.hi,guard,?_⟩
  · have v := u.hh
    rcases last with a1|a1
    · rw [show H a c (duo a c P (a+i) (a+j)) 2=H a c P 2 from
        popEq (fun _ b w => duoSame (by omega) (by omega) (by omega) (by omega)),v]
    have h : H a c (duo a c P (a+i) (a+j)) 2+2=H a c P 2 :=
      duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
    omega
  have v := u.start
  rcases first with a1|a1
  · have h : U a (duo a c P (a+i) (a+j)) x+2=U a P x :=
      duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
    omega
  rw [show U a (duo a c P (a+i) (a+j)) x=U a P x from
    popEq (fun _ b w => duoSame (by omega) (by omega) (by omega) (by omega)),v]

theorem Two.upper (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (u : Two a c x P) (l : x≤i) (r : i<a-1) (p : P (a+i)) :
    Answer a c (Twice a c) (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := u.hi; have := u.le
  have q := u.hh; have e := u.even; have n := u.start
  have j : c-2<k a c+2 := by unfold k; omega
  by_cases m : i<k a c+2
  · have d : pop P (a+x) (a+k a c+2)%2=0 := by
      unfold U at n; unfold H at q; unfold above at e
      rw [Gap.add _ (j:=a+x) (by omega) (by omega),
        Gap.add _ (l:=a+x) (j:=a+k a c+2) (by omega) (by unfold k; omega)] at e
      omega
    obtain ⟨y,v,w,t,k'⟩ := popOther (by omega) (by omega) p d
    rw [←Nat.add_sub_of_le (by omega : a≤y)] at t
    exact u.recur s (by omega) r p (by omega) (by unfold k at w; omega) t
      (by omega) (.inr (by omega)) (.inl (by omega))
  by_cases z : ∃ y, a+k a c+2≤y ∧ y<2*a-1 ∧ y≠a+i ∧ P y
  · obtain ⟨y,v,w,k',t⟩ := z
    rw [←Nat.add_sub_of_le (by omega : a≤y)] at t
    exact u.recur s (by omega) r p (by omega) (by omega) t
      (by omega) (.inr (by omega)) (.inr (by omega))
  left
  have last := u.last
  rw [show 2*a-1=a+(a-1) by omega] at last
  obtain ⟨w1,n1⟩ := twinPair s (by omega) u.twin u.even (by omega) (by omega)
    (by omega) (by omega) (by omega) p last
  apply done (survives last (by omega) (by omega))
  apply emptyTwo s ll hl hh w1 n1 ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.b2)
  · apply pop0; intro y v' w' t'
    rw [duoBefore (by omega) (by omega)] at t'
    exact z ⟨_,v',by omega,t'.2.1,t'.1⟩
  obtain ⟨z,l',r',p'⟩ := u.extra
  exact ⟨z,l',by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr p'⟩

#print axioms Two.upper

end
end NearPass.LowC
