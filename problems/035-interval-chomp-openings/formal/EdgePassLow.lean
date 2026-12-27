import EdgePassEntry
namespace EdgePass
open Interval Rim
noncomputable section
variable {a c x y : Nat} {P : Board}

theorem lastShape (s : Size a c) (k : low a c x) (l : 2*c≤x) (t : Nat) :
    cut a c (cut a c (initial a c) x) (2*a+x-1) t ↔
    (plain a c t ∧ t≠x) ∨ t=a+c+1 ∨ (a+c+2≤t ∧ t<a+x) ∨
    (2*a+1+x-c≤t ∧ t<2*a+x-1) := by
  have := s.width; have := s.offset
  unfold low at k; unfold cut initial hole plain D; omega

theorem lastEntry (s : Size a c) (k : low a c x) (v : x%2=1) (l : 2*c≤x) :
    Good a c (duo a c (initial a c) x (2*a+x-1)) := by
  have := s.width; have := s.offset; have := s.even; have := k.1; have := k.2
  apply switch s ⟨(firstFrame s k).stay s (by omega),?_,?_,?_,?_⟩
  · intro t p; rw [lastShape s k l] at p
    unfold plain at p ⊢; unfold Jay far; omega
  · rw [lastShape s k l]; omega
  · unfold jCount
    rw [interval (i:=a+c+2) (j:=a+x) (by omega) (by
      intro t f g; rw [lastShape s k l]; unfold plain; omega)]
    omega
  unfold fCount
  rw [interval (i:=2*a+1+x-c) (j:=2*a+x-1) (by omega) (by
    intro t f g; rw [lastShape s k l]; unfold plain; omega)]
  omega

theorem lower (s : Size a c) (k : low a c x) :
    ¬goodAt a c (mark a c) (initial a c) x := by
  have := s.width; have := s.offset; have := k.1; have := k.2
  intro w
  apply (recursion.mp w.2).2
  by_cases e : x=c+1
  · have f : Follow a c x (2*a+2) := .inl ⟨e,rfl⟩
    exact ⟨_,allowed s k f,evenEntry s k f (.inl e)⟩
  have h : Follow a c x (a+c+1) := .inr ⟨by omega,rfl⟩
  by_cases v : x%2=0
  · exact ⟨_,allowed s k h,evenEntry s k h (.inr v)⟩
  by_cases l : x<2*c
  · exact ⟨_,allowed s k h,oddEntry s k h e (by omega) l⟩
  exact ⟨_,⟨.inr (by omega),by unfold D; omega⟩,lastEntry s k (by omega) (by omega)⟩

theorem upper (s : Size a c) :
    ¬goodAt a c (mark a c) (initial a c) (2*a+2) := by
  have := s.width; have := s.offset
  intro w
  apply (recursion.mp w.2).2
  refine ⟨c+1,⟨.inl (by omega),by unfold D; omega⟩,?_⟩
  change Good a c (duo a c (initial a c) (2*a+2) (c+1))
  rw [swapped]
  exact evenEntry s ⟨by omega,by omega⟩ (.inl ⟨rfl,rfl⟩) (.inl rfl)

theorem combine (s : Size a c)
    (b : ∀ {t}, a≤t → t≤a+2 → ¬goodAt a c (mark a c) (initial a c) t)
    (h : ∀ {t}, 2*a≤t → t≤2*a+1 → ¬goodAt a c (mark a c) (initial a c) t) :
    boundary a c := by
  rintro t (k|⟨l,r⟩|⟨l,r⟩)
  · exact lower s k
  · exact b l r
  by_cases e : t=2*a+2
  · subst t; exact upper s
  exact h l (by omega)

#print axioms lower
#print axioms upper
#print axioms combine
end
end EdgePass
