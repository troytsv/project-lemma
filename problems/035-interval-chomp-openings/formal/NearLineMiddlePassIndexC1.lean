import NearLineMiddlePassIndexCover
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem wayC (s : Size a c) (f : Frame a c P) (no : ¬P (3*a)) :
    ∀ z, 3*a≤z → cut a c P (2*a+1) z → 3*a+k a c+1≤z ∧ z<4*a := by
  have := s.width;have := s.offset
  intro z j p
  have : z≠3*a := fun e=>no (e ▸ p.1)
  have : z≠4*a := fun e=>no (f.field.2.2 _ p.1 (3*a) (.inr (by omega)) (by unfold D;omega))
  have := p.2;unfold D at this;unfold k;omega

theorem Scar.cover (s : Size a c) (f : Scar a c i P)
    (u : ¬P (3*a)) (m : k a c<i) :
    Cover a c (cut a c P (2*a+1)) := by
  have := s.width;have := s.offset;have := f.hi
  have ke : k a c=a+1-c := rfl
  refine ⟨f.toFrame.keep (by omega),
    fun _ j l=>survives (f.fullB _ j l) (by omega) (by omega),?_,
    survives ((f.fullC _ (by omega) (by omega)).mpr (by omega)) (by omega) (by omega),?_⟩
  · intro z j l
    rw [cut,f.fullC _ j (by omega)];unfold D;omega
  intro z p j
  have t := wayC s f.toFrame u z j p
  have := f.noD s p.1 j t.2
  omega

theorem Scar.highC1 (s : Size a c) (f : Scar a c i P) (v₀ : i=a-4 → P (4*a-5)) (u : ¬P (3*a)) :
    ∀ z, 3*a≤z → (cut a c P (2*a+1) z ↔ 3*a+k a c+1≤z ∧ z<3*a+i) := by
  have := s.width;have := s.offset;have := f.hi
  have ke : k a c=a+1-c := rfl
  intro z j
  constructor
  · intro p;have h := wayC s f.toFrame u _ j p
    exact ⟨h.1,f.noD s p.1 j h.2⟩
  intro h
  refine ⟨?_,by unfold D;omega⟩
  by_cases v : z=4*a-5 ∧ i=a-4
  · exact v.1.symm ▸ v₀ v.2
  exact f.fullD _ (by omega) (by omega) (by omega)

theorem Scar.canopy (s : Size a c) (f : Scar a c i P) (v₀ : i=a-4 → P (4*a-5)) (st : Stamp a c P n)
    (m : k a c<i) (g : on n .z) (y : on n .y=false)
    (h : on n .x=false) (u : on n .o=false) :
    Canopy a c (cut a c P (2*a+1)) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd;have := f.odd;have := f.hi
  have ke : k a c=a+1-c := rfl
  have d : ¬P (3*a) := st.not .o u
  let Q := cut a c P (2*a+1)
  have w : ∀ z, 2*a+k a c≤z → z<3*a → (Q z ↔ z<3*a-2 ∧ z≠2*a+i) := by
    intro z j l
    unfold Q;rw [cut];unfold D
    by_cases v : z<3*a-3
    · rw [f.fullC _ (by omega) v];omega
    rcases (show z=3*a-3 ∨ z=3*a-2 ∨ z=3*a-1 by omega) with rfl|rfl|rfl
    · exact iff_of_true ⟨st.has .z g,by omega⟩ (by omega)
    · exact iff_of_false (fun p=>st.not .y y p.1) (by omega)
    exact iff_of_false (fun p=>st.not .x h p.1) (by omega)
  refine ⟨f.cover s d m,?_,?_,?_,?_⟩
  · intro z j l p;have := (w _ (by omega) l).mp p;omega
  · intro _ _;exact (w _ (by omega) (by omega)).mpr (by omega)
  · change Anchor.far a c Q%2=0
    have cnt := cutCount (P:=Q) (l:=2*a+k a c) (r:=3*a-2) (x:=2*a+i) (by omega) (by omega)
      (by intro z j t;rw [w _ j (by omega)];omega)
    unfold Anchor.far
    rw [Gap.add _ (j:=3*a-2) (by omega) (by omega),
      pop0 (l:=3*a-2) (by intro z j t p;have := (w _ (by omega) (by omega)).mp p;omega)]
    omega
  have t := f.highC1 s v₀ d
  rw [Gap.add _ (j:=3*a+k a c+1) (by omega) (by omega),
    Gap.add _ (l:=3*a+k a c+1) (j:=3*a+i) (by omega) (by omega),
    pop0 (l:=3*a) (by intro z j r p;have := (t _ j).mp p;omega),
    pop0 (l:=3*a+i) (by intro z j r p;have := (t _ (by omega)).mp p;omega),
    popfull (fun _ j h=>(t _ (by omega)).mpr ⟨j,h⟩)]
  omega

#print axioms Scar.canopy

end
end NearPass.Index
