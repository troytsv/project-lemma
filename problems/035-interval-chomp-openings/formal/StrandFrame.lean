import StrandGraph

namespace Interval.Strand.Reply
variable {a c i x y : Nat} {C M T P : Board}

structure Frame (a c : Nat) (C M T : Board) : Prop where
  front : ∀ x, anchor a x → C x
  apart : ∀ x, M x → ¬C x
  cover : ∀ x, M x → ∃ t, T t ∧ (x=t ∨ x=t+1)
  mates : ∀ t, T t → M t ∧ M (t+1)
  touch : ∀ x, C x → ∀ t, T t → (D a c x t ↔ D a c x (t+1))
  keep : ∀ x, C x → ∀ t, T t → ¬ D a c t x ∧ ¬ D a c (t+1) x
  lands : ∀ s, T s → ∀ t, T t →
    (D a c s t ∨ D a c (s+1) t ↔ D a c s (t+1) ∨ D a c (s+1) (t+1))

theorem Frame.seal (w : Frame a c C M T) (s : Size a c) (u : Nat) (v : u ∈ safe)
    (b : bounded P) (e : ∀ x, P x ↔ M x ∨ pos 16 (site a c) u x)
    (f : ∀ x, pos 16 (site a c) u x → C x) :
    Loss a c (mark a) P := by
  have p : Weave a c (mark a) P C T := by
    refine ⟨by have := s.bound;have := s.line;omega,?_,?_,fun Q _ => markOnly w.front Q,
       w.touch,w.keep,w.lands⟩
    · intro x q
      exact ((e x).mp q).symm.imp (f x) (w.cover x)
    intro t h
    exact iff_of_true ((e _).mpr (.inl (w.mates t h).1)) ((e _).mpr (.inl (w.mates t h).2))
  have o : only C P = pos 16 (site a c) u := by
    funext j; apply propext
    exact ⟨fun ⟨q,g⟩ => ((e j).mp q).resolve_left (fun m => w.apart j m g),
      fun h => ⟨(e _).mpr (.inr h),f _ h⟩⟩
  rw [p.erase b,o]
  exact solved s _ v

def counter (a c x y : Nat) :=
  goodAt a c (mark a) (cut a c (field a c) x) y ∧
  goodAt a c (mark a) (cut a c (field a c) y) x

theorem answer (_s : Size a c) (vx : x≤c ∨ a-1≤x) (vy : y≤c ∨ a-1≤y)
    (n : ¬D a c x y) (n' : ¬D a c y x)
    (h : Loss a c (mark a) (duo a c (field a c) x y)) :
    counter a c x y := by
  have e : duo a c (field a c) x y = duo a c (field a c) y x := by
    funext j;apply propext
    exact ⟨fun ⟨⟨q,d⟩,f⟩ => ⟨⟨q,f⟩,d⟩, fun ⟨⟨q,d⟩,f⟩ => ⟨⟨q,f⟩,d⟩⟩
  refine ⟨⟨⟨by unfold field hole;omega,n⟩,h⟩,⟨by unfold field hole;omega,n'⟩,?_⟩
  rw [e] at h
  exact h

theorem baseMask (_s : Size a c) (x : Nat) :
    pos 16 (site a c) 7325 x ↔ x=0 ∨ x=2 ∨ x=a-1 ∨ x=a ∨ x=2*a ∨ x=c ∨ x=c-1 ∨ x=2*a-1 := by
  simp only [posNext,posEmpty,site]
  simp +decide
  omega
end Interval.Strand.Reply
