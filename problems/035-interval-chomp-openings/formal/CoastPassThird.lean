import CoastPassLift
namespace Screen.Coast.Wing
open Interval Layers Current.Wide.Arch
open Screen.DuoPass
noncomputable section
variable {a c k n i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000

structure Checks (a c k n : Nat) : Prop where
  front : ∀ x, a-2≤x → x≤a → Fixed a c n (flat a c x) 0 (lowReply a n (x+n-a))
  first : ∀ x, a-2≤x → x<a → Fixed a c n (raised a c n x) (5*a+(n-1))
    (highReply a k n x (x+n-a))
  second : ∀ x, a-2≤x → x<a → Fixed a c n (clear a c n x) (other a x)
    (highReply a k n x (n-2))
  third : ∀ x, a-2≤x → x<a → Fixed a c n (last a c n x) 0 (lowReply a (n-2) (n-2))

/-- Removing the second Y and X1 leaves all Z with index from 2 to n−2 intact. -/
theorem lastPlay (s : Bounds a c k n) (l : a-2≤x) (u : x<a)
    (v : inside (5*a+(k+2)) (6*a-2) W) :
    cut a c (augment (clear a c n x) W) (other a x) (4*a+1) ∧
      duo a c (augment (clear a c n x) W) (other a x) (4*a+1) =
      augment (last a c n x) W := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine ⟨⟨.inl ⟨.inl ⟨by omega,point s (by omega),by omega,by omega⟩,by unfold D;omega⟩,
    by unfold other D;omega⟩,?_⟩
  funext t;apply propext
  refine ⟨?_,?_⟩
  · rintro ⟨⟨p|p,h⟩,d⟩
    · exact .inl ⟨⟨p,h⟩,d⟩
    exact .inr p
  rintro (⟨⟨p,h⟩,d⟩|m)
  · exact ⟨⟨.inl p,h⟩,d⟩
  have :=v _ m
  exact ⟨⟨.inr m,by unfold other D;omega⟩,by unfold D;omega⟩

theorem clearEven (s : Bounds a c k n) (g : Checks a c k n) (l : a-2≤x) (u : x<a)
    (v : inside (5*a+(k+2)) (6*a-2) W) (e : pop W (5*a+(k+2)) (6*a-2)%2=0) :
    Loss a c off (augment (clear a c n x) W) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have d:=clearDock s l
  refine carry d.cap (by omega) v e ?_ (by omega)
  intro V h z b r
  by_cases h₀ : b=other a x
  · subst b
    obtain ⟨p,q⟩:=lastPlay s l u h
    have t:=standard s (finalDock s l u) (g.third x l u) (finalRule s l u) (by omega) h z
    intro w
    exact (recursion.mp w).2 ⟨_,p,by change Loss a c off (duo _ _ _ _ _);rwa [q]⟩
  exact turns s d (g.second x l u) (clearRule s l u) h b r h₀

#print axioms clearEven
end
end Screen.Coast.Wing
