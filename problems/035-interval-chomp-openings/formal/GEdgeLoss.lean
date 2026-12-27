import GEdgeRet
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Edge.isTop (g : F a c r d m s) (f : Edge a c d m P)
    (e : flank a m P%2=0) (p : win a c d m P x) :
    2*a-1≤x ∧ x<2*a+m-1 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have u := p.1
  have no := recursion.mp p.2
  by_cases h : a≤x
  · rcases f.upper _ h u with z|z
    · have v : flank a m (cut a c P x)+1=flank a m P :=
        popDrop h z u (fun _ l q=>and_congr_right fun _=>by unfold D; omega)
      exact False.elim (no.2 ⟨_,(f.up g h).cross g (by omega)⟩)
    exact z
  apply False.elim
  by_cases l : x<m-1
  · exact no.1 (f.attack g l u)
  have n : x≠m-1 := by rintro rfl; exact f.hole u
  by_cases k : x≤d
  · exact no.2 ⟨_,f.clear g (by omega) k u⟩
  apply no.2
  rcases f.row.1 x u with z|z
  · have x0 : x=d+1 := by omega
    subst x
    have q := f.on (a-3) (by omega) (.inr (by omega)) (by omega)
    refine ⟨a-3,⟨q,by unfold D; omega⟩,?_⟩
    change lost a c d m (duo a c P (d+1) (a-3))
    rw [swapped]; exact f.tips g e q (by omega) (by omega)
  exact ⟨d+1,(before (by omega)).mpr
    (f.on _ (by omega) (.inl (by omega)) (by omega)),f.tips g e u z (by omega)⟩

theorem Edge.result (g : F a c r d m s) (f : Edge a c d m P) :
    lost a c d m P ↔ flank a m P%2=0 ∧ pop P (2*a-1) (2*a+m-1)%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  by_cases l : flank a m P%2=0
  · rw [and_iff_right l]
    refine oneRow (I:=fun Q=> Edge a c d m Q ∧ flank a m Q%2=0) ⟨f,l⟩
      ⟨2*a+m-1,?_⟩ (by omega) ?_ (fun _ v _=>v.1.isTop g v.2) ?_
    · intro z p
      by_cases k : a≤z
      · have := f.upper _ k p; omega
      omega
    · intro Q u p
      have := (u.1.live g).1; have := (bellIff.mp p).1; omega
    intro Q k i u _ _
    exact ⟨k.1.up g (by omega),by
      have v : flank a m (cut a c Q i)=flank a m Q :=
        popEq (fun _ _ l=>before (by omega))
      rw [v]; exact k.2⟩
  exact iff_of_false (fun h=>(recursion.mp h).2 ⟨_,f.cross g (by omega)⟩) (fun q=>l q.1)

#print axioms Edge.result

end
end EvenG
