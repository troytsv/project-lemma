import NearLineMiddlePassDoubleCount
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


def filled (a c : Nat) (P : Board) : Board := fun z=>P z ∨ 3*a<z ∧ z<3*a+(c-2)

theorem fill (s : Size a c) (f : Core a c i P) (lim : ∀ z, P z → z<4*a) :
    Scar a c i (filled a c P) := by
  have := s.width;have := s.offset
  have g : Frame a c (filled a c P) := by
    refine ⟨⟨?_,by intro z l;omega,?_⟩,fun _ l h=>Or.inl (f.base _ l h)⟩
    · rintro z (p|p)
      · exact f.field.1 _ p
      exact .inr (by omega)
    rintro z (p|p) x h d
    · exact .inl (f.field.2.2 z p x h d)
    rcases d with rfl|d
    · exact .inr p
    by_cases n : x<a
    · exact .inl (f.base _ n h)
    by_cases y : x<2*a
    · exact .inl (f.fullB _ (by omega) y)
    exact .inl (f.before s (by omega) (by omega))
  have h : ∀ z, filled a c P z → z<4*a := by
    rintro z (p|p)
    · exact lim _ p
    omega
  refine ⟨⟨g,f.lo,f.hi,f.odd,fun _ j v=>.inl (f.fullB _ j v),?_,
    fun _ j v w=>.inl (f.fullD _ j v w)⟩,
    fun _ l r=>Or.inr ⟨l,r⟩,fun _ p=>by have := h _ p;omega,fun _ p=>by have := h _ p;omega⟩
  intro z j v;unfold filled;rw [f.fullC _ j v];omega

theorem restoreLow (law : Quiet a c (filled a c P) x)
    (cover : ∀ z, 3*a<z → z<3*a+(c-2) → ¬P z → D a c x z) :
    Quiet a c P x := by
  have e : cut a c (filled a c P) x = cut a c P x := by
    funext z;apply propext
    refine ⟨fun p=>⟨?_,p.2⟩,fun p=>⟨Or.inl p.1,p.2⟩⟩
    rcases p with ⟨p|p,h⟩
    · exact p
    exact Classical.byContradiction fun n=>h (cover _ p.1 p.2 n)
  exact fun p=>law ⟨Or.inl p.1,by rw [e];exact p.2⟩

theorem lastAny (s : Size a c) (f : Core a c i P) (lim : ∀ z, P z → z<4*a)
    (z : P (3*a-3) → k a c<i) : Quiet a c P (2*a-1) := by
  have := s.width;have := s.offset
  apply restoreLow ((fill s f lim).last s (by
    rintro (p|p)
    · exact z p
    omega))
  intro z l h _;unfold D;omega

theorem Chip.flank {tip : Bool} (s : Size a c) (f : Chip a c i n t tip P)
    (pin : ¬P (3*a+(c-2))) (l : c-1<x) (h : x<(c-2)+(c-1)) (e : x%2=0) :
    Quiet a c P (a+x) := by
  have := s.width;have := s.offset;have := s.even;have := f.edge
  by_cases y : x-(c-1)≤t
  · apply f.skip s (by omega) h e pin
    unfold LowParity
    have := cutCount (l:=3*a+(x-(c-1))) (r:=3*a+(c-2)) (x:=3*a+t)
      (by omega) (by omega) (P:=P) (by intro z j k;exact f.gap _ (by omega) k)
    omega
  apply restoreLow ((fill s f.toCore f.limit).noFlag s l h e (fun p=>pin (p.resolve_right (by omega))))
  intro z l h p
  have := mt (f.gap _ l h).mpr p
  unfold D;omega


end
end NearPass.Index
