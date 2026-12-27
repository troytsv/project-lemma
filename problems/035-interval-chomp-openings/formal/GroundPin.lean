import Pin

namespace Rim
open Interval
noncomputable section

variable {a c n o h z t x : Nat} {P : Board}

theorem Line.keys (u : Line n o h z t) :
    (t=1 ∨ h=0) ∧ (h=1 ∨ h=0) ∧ (n%2=0 ∨ z%2=1) := by
  cases u <;> omega

theorem groundSafe (s : Size a c) (u : Ground a c P) : ¬mark a c P := by
  rintro (f|⟨m,k⟩)
  · exact f (u.toFloor.quiet s)
  rw [u.toFloor.sum] at m
  have v := u.line
  unfold table at v
  cases v <;> omega

theorem Deck.zeroW (s : Size a c) (d : Deck a c P) : W a c P=0 := by
  have := s.width; have := s.offset
  apply pop0; intro x l r p
  have e := d.rangeOK x p
  omega

theorem groundXY (s : Size a c) (u : Ground a c P) (hx : x=1 ∨ x=2)
    (p : P x) : Return a c (Ground a c) (cut a c P x) := by
  have := s.width; have := s.offset
  by_cases v : Five.small (front (cut a c P x)) (back a (cut a c P x))
  · have key := pinXY s u.toFloor hx v
    have h : edge a P=1 := by
      have e := u.line.keys.2.1
      unfold edge at e ⊢
      rcases key with ⟨_,_,k⟩|⟨_,_,k⟩
      · omega
      exact k
    by_cases ev : N c P%2=0
    · have q := u.toFloor.sum
      exact lowTip s (by omega) p (by omega)
    have odd : O a c P%2=1 := by
      have vt := u.line
      unfold table at vt
      cases vt <;> omega
    have b : Base a c (cut a c P x) := by
      refine ⟨?_,?_,?_⟩
      · intro y r
        have e := u.rangeOK y r.1
        have w := r.2
        unfold D at w
        unfold middle high
        omega
      · rcases key with ⟨f,_,_⟩|⟨f,_,_⟩ <;> omega
      rw [show N c (cut a c P x) = N c P from cPop (by omega) (by omega)]
      omega
    have o : O a c (cut a c P x) = O a c P := cPop (by omega) (by omega)
    obtain ⟨y,l,r,py⟩ := popPoint (show O a c (cut a c P x)≠0 by omega)
    obtain ⟨b',f,q,w,k⟩ := goO s b ⟨l,r⟩ py
    refine .inr ⟨_,py,.inr (terminal s ⟨b',?_,?_,by rw [w],fun j => False.elim (j w)⟩)⟩
    · rw [f,q]
      rcases key with ⟨_,j,_⟩|⟨j,_,_⟩ <;> omega
    left; rw [q]; refine ⟨?_,by omega⟩
    unfold normal
    rcases key with ⟨_,j,_⟩|⟨_,j,_⟩ <;> right <;> omega
  exact .inl (.inl v)

theorem groundPin (s : Size a c) (u : Ground a c P) (h : pin a x) (p : P x) :
    Return a c (Ground a c) (cut a c P x) := by
  rcases h with l|⟨l,r⟩
  · by_cases e : x=0
    · subst x; exact .inl (.inl (pin0 s u.toFloor))
    exact groundXY s u (by omega) p
  exact .inl (.inl (pinQ s u.toFloor l r u.line.keys.1))

end
end Rim
