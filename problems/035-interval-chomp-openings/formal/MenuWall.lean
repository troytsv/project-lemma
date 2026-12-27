import MenuBase
namespace Twins
open JournalSix Fixed Interval
noncomputable section
variable {a c i k h q d n u t j v w : Nat} {P : Board}

open Gap
variable {x y z b e : Nat}
theorem Room.firstWall (m : Room a c) (t : Answer a c (2*a) y) : y<2*a := by
  have := m.big; have := m.three; have := m.oc
  apply Nat.lt_of_not_ge
  intro l
  have no := (t.real m.reg (by omega)).2
  have f := ((whole a c (2*a) (Physical.Board a c)).cutAt (x:=2*a) (by omega)).cutAt l
  by_cases hi : 3*a-c+1≤y ∧ y<3*a
  · apply m.press f c (by omega) _ _ _ no
    · apply popOne (x:=2*a) (by omega) (by omega) (by omega)
      intro z u v
      simp only [cut, m.upper u,true_and,D];omega
    · apply popAll (by omega);intros;omega
    · rw [pop0]
      intro z u v p
      exact p.1.2 (by unfold D; omega)
  apply m.press f 0 (by omega) _ _ _ no
  · apply popAll (by omega);intros;omega
  · apply popAll (by omega)
    intro z u v
    exact ⟨⟨m.upper (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · apply popAll (by omega);intros;omega


theorem Room.noThree (m : Room a c) (t : Answer a c (3*a-1) y) : y≠3*a := by
  have := m.big;have := m.three;have := m.oc
  rintro rfl
  have no := (t.real m.reg (by omega)).2
  have f := ((whole a c (2*a) (Physical.Board a c)).cutAt (x:=3*a-1) (by omega)).cutAt
    (x:=3*a) (by omega)
  apply m.press f (c+1) (by omega) _ _ _ no
  · apply popAll (by omega)
    intro z u v;exact ⟨⟨m.upper u,by unfold D;omega⟩,by unfold D;omega⟩
  · apply popAll (by omega);intros;omega
  · apply popAll (by omega)
    intro z u v;exact ⟨⟨m.upper (by omega),by unfold D;omega⟩,by unfold D;omega⟩

theorem unshared (r : Region a c) (p : Physical.Board a c x) (d : x<z) (g : D a c x z)
    (t : Answer a c x y) (l : ¬D a c y x) : ¬Answer a c z y := by
  intro b
  have e := (t.real r p.1).2
  have h := (b.real r (by omega)).2
  apply (recursion.mp h).2
  refine ⟨x,⟨⟨p,by unfold D;omega⟩,l⟩,?_⟩
  have same : cut a c (duo a c (Physical.Board a c) z y) x =
      duo a c (Physical.Board a c) x y := by
    funext u;apply propext;unfold duo cut
    exact ⟨fun q => ⟨⟨q.1.1.1,q.2⟩,q.1.2⟩,
      fun q => ⟨⟨⟨q.1.1,fun j => q.1.2 (D.trans g j)⟩,q.2⟩,q.1.2⟩⟩
  rw [show cut a c (cut a c (cut a c (Physical.Board a c) z) y) x=_ from same]
  exact e


end
end Twins
