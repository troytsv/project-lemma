import EightHeadNextSpec
namespace Interval.Eight.Next.End
open Rim
noncomputable section
variable {a x : Nat} {P : Board}
set_option maxHeartbeats 1000000

def NestRule (a : Nat) := ∀ {Q : Board}, Closed a Q → (∀ z,Q z → z<a+(a-7)) →
    (Loss a 8 (Fedge a) Q ↔ ¬Fedge a Q ∧ pop Q 0 a%2=0 ∧ pop Q a (2*a)%2=0)

structure Last (a : Nat) (P : Board) : Prop where
  lo : 31 ≤ a
  odd : a%2=1
  f : Closed a P
  cap : ∀ z, P z → z≤a+(a-7)
  top : P (a+(a-7))
  gap : ¬P (a-6)

variable (h : Last a P)
include h

theorem Last.pred (hx : 1≤x) (ix : x<a-15 ∨ (a-8≤x ∧ x≤a-7)) : P x := by
  have := h.lo
  exact h.f.2.2 _ h.top x (by unfold track hole; omega) (by unfold D; omega)

theorem Last.quiet : ¬Fedge a P := by
  have := h.lo
  rintro ⟨_,d|d⟩
  · exact h.gap d
  exact d.mp (h.pred (by omega) (.inr (by omega))) (h.pred (by omega) (.inr (by omega)))

theorem Last.keep (t : ¬D a 8 x (a+(a-7))) : Last a (cut a 8 P x) :=
  ⟨h.lo,h.odd,Front.cutAt h.f (Nat.zero_le x),fun z q=>h.cap z q.1,⟨h.top,t⟩,fun p=>h.gap p.1⟩

theorem Last.noLast (t : D a 8 x (a+(a-7))) :
    ∀ z, cut a 8 P x z → z<a+(a-7) := by
  intro z q
  have := h.cap z q.1
  exact Nat.lt_of_le_of_ne this (fun e=>q.2 (e.symm ▸ t))

/-- If the initial point remains, the forced low part and first two marks
give an even number. An odd bottom therefore has an isolated end point. -/
theorem Last.isolated (p : P 0) (g : pop P 0 a%2=1) :
    ∃ y, a-5≤y ∧ y<a ∧ P y := by
  have := h.lo
  have := h.odd
  apply popPoint
  rw [popAdd P (j:=a-15) (by omega) (by omega),
    popAdd P (l:=a-15) (j:=a-8) (by omega) (by omega),
    popAdd P (l:=a-8) (j:=a-6) (by omega) (by omega),
    popAdd P (l:=a-6) (j:=a-5) (by omega) (by omega),
    popfull (l:=0) (r:=a-15) (by
      intro z l u; by_cases e:z=0
      · exact e.symm ▸ p
      exact h.pred (by omega) (.inl u)),
    pop0 (l:=a-15) (r:=a-8) (by intro z i j q; have := h.f.1 z q;unfold track hole at this;omega),
    popfull (l:=a-8) (r:=a-6) (by intro z l u;exact h.pred (by omega) (.inr (by omega))),
    pop0 (l:=a-6) (r:=a-5) (by intro z l u q;exact h.gap ((show z=a-6 by omega) ▸ q))] at g
  omega

variable (nr : NestRule a)
include nr

/-- A₁ clears the whole upper part when A₀ is absent. -/
theorem Last.absent (off : ¬P 0) (g : pop P 0 a%2=1) :
    ¬Loss a 8 (Fedge a) P := by
  have := h.lo
  have p : P 1 := h.pred (by omega) (.inl (by omega))
  have d : D a 8 1 (a+(a-7)) := by unfold D;omega
  intro w
  refine (recursion.mp w).2 ⟨_,p,(nr (Front.cutAt h.f (Nat.zero_le _))
    (h.noLast d)).mpr ⟨?_,?_,?_⟩⟩
  · rintro ⟨_,q|q⟩
    · exact h.gap q.1
    exact q.mp ⟨h.pred (by omega) (.inr (by omega)),by unfold D;omega⟩
      ⟨h.pred (by omega) (.inr (by omega)),by unfold D;omega⟩
  · have := dPop (a:=a) (c:=8) (l:=0) (r:=a) (by omega) (by omega) (by omega) p
    omega
  rw [pop0 (by
    intro z l u q
    have := h.cap z q.1; have x:=q.2;unfold D at x
    exact off (h.f.2.2 _ q.1 0 (.inl (by omega)) (by unfold D;omega)))]

/-- Removing the last upper point fixes an odd upper count. -/
theorem Last.oddUpper (g : pop P 0 a%2=0) (u : pop P a (2*a)%2=1) :
    ¬Loss a 8 (Fedge a) P := by
  have := h.lo
  intro w
  refine (recursion.mp w).2 ⟨_,h.top,(nr (Front.cutAt h.f (Nat.zero_le _))
    (h.noLast (.inl rfl))).mpr ⟨?_,?_,?_⟩⟩
  · rintro ⟨_,q|q⟩
    · exact h.gap q.1
    exact q.mp ⟨h.pred (by omega) (.inr (by omega)),by unfold D;omega⟩
      ⟨h.pred (by omega) (.inr (by omega)),by unfold D;omega⟩
  · rw [cPop (by omega) (.inr (by omega))];exact g
  have := dPop (a:=a) (c:=8) (l:=a) (r:=2*a) (by omega) (by omega) (by omega) h.top
  omega

end
end Interval.Eight.Next.End
