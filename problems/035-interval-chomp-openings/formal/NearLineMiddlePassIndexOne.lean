import NearLineMiddlePassIndexRare
namespace NearPass.Table
open Interval NearRim Band Index
noncomputable section
variable {a c x y i j l r z : Nat} {P Q : Board} {n : Name}
set_option maxHeartbeats 1300000
open Name


theorem State.one (s : Size a c) (cover : CoverLaw a c) (v : State a c n P)
    (o : ¬P (3*a)) (w : ¬P (3*a-1))
    (f : x=3*a-3 ∧ P x ∧ P (3*a-2) ∨ x=4*a-4 ∧ ¬P (3*a-3) ∧ ¬P (3*a-2) ∧ ¬P (4*a-3) ∧ ¬P (4*a-2)) :
    Index.Quiet a c P (2*a+1) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have ke : k a c=a+1-c := rfl
  have g : x=3*a-3 ∨ x=4*a-4 := by rcases f with h|h;exact .inl h.1;exact .inr h.1
  let Q := duo a c P (2*a+1) x
  have l : ∀ z, a≤z → z<3*a-3 → (Q z ↔ z≠2*a+1) := by
    intro z j t;unfold Q;rw [duoEq,and_iff_right (v.prefixC _ j t)];unfold D;omega
  have h : ∀ z, 3*a≤z → (Q z ↔ 3*a+k a c+1≤z ∧ z<3*a+(x-(if x=3*a-3 then 2*a else 3*a))) := by
    intro z j
    constructor
    · intro p
      have y := wayC s v.toFrame o _ j p.1
      have u := p.2;unfold D at u
      have d : z≠4*a-1 := fun e=>v.skip (e ▸ p.1.1)
      rcases f with g|g
      · rw [ite_eq_left g.1];omega
      have : z≠4*a-3 := fun e=>g.2.2.2.1 (e ▸ p.1.1)
      have : z≠4*a-2 := fun e=>g.2.2.2.2 (e ▸ p.1.1)
      split <;> omega
    intro p
    split at p <;> refine ⟨⟨v.prefixD _ (by omega) (by omega) (by omega),by unfold D;omega⟩,
      by unfold D;omega⟩
  have cv : Cover a c Q := ⟨duoFrame v.toFrame (by omega) (by omega),
    fun _ j t=>(l _ j (by omega)).mpr (by omega),fun _ j t=>l _ (by omega) (by omega),
    (l _ (by omega) (by omega)).mpr (by omega),by
      intro z p j;have := (h _ j).mp p;split at this <;> omega⟩
  apply refute (y:=x)
  refine ⟨⟨?_,by unfold D;omega⟩,?_⟩
  · rcases f with f|f
    · exact f.2.1
    exact v.prefixD _ (by omega) (by omega) (by omega)
  change Loss a c off Q
  rcases f with ⟨e,_,y⟩|⟨e,z,y,_⟩
  · apply cover.ridge (h:=c-4)
    refine ⟨cv,by omega,by omega,by omega,
      fun _ j t=>(l _ (by omega) (by omega)).mpr (by omega),?_,?_,?_,?_,
      ⟨⟨y,by unfold D;omega⟩,by unfold D;omega⟩,fun p=>w p.1.1⟩
    · intro z j;rw [h _ j, ite_eq_left e];omega
    · intro z j t;omega
    · intro j;omega
    exact fun _ p=>p.2 (.inl e)
  apply cover.can
  refine ⟨cv,?_,fun _ _=>(l _ (by omega) (by omega)).mpr (by omega),?_,?_⟩
  · intro t j b p
    rcases (show t=3*a-2 ∨ t=3*a-1 by omega) with rfl|rfl
    · exact y p.1.1
    exact w p.1.1
  · unfold Anchor.far
    rw [Gap.add _ (j:=3*a-3) (by omega) (by omega),
      popfull (fun _ j t=>(l _ (by omega) t).mpr (by omega)),pop0 (l:=3*a-3) (by
        intro t j b p
        rcases (show t=3*a-3 ∨ t=3*a-2 ∨ t=3*a-1 by omega) with rfl|rfl|rfl
        · exact z p.1.1
        · exact y p.1.1
        exact w p.1.1)]
    omega
  have d : ∀ z, 3*a≤z → (Q z ↔ 3*a+k a c+1≤z ∧ z<4*a-4) := by
    intro z j;rw [h _ j,ite_eq_right (by omega)];omega
  rw [Gap.add _ (j:=3*a+k a c+1) (by omega) (by omega),
    Gap.add _ (l:=3*a+k a c+1) (j:=4*a-4) (by omega) (by omega),
    pop0 (l:=3*a) (by intro z j r p;have := (d _ j).mp p;omega),
    pop0 (l:=4*a-4) (by intro z j r p;have := (d _ (by omega)).mp p;omega),
    popfull (fun _ j u=>(d _ (by omega)).mpr ⟨j,u⟩)]
  omega

end
end NearPass.Table
