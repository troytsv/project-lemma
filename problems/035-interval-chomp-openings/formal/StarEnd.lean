import StarMoves
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}

theorem Star.moveB (s : Star a c r m P) (u : i<a) (p : T a P i)
    (ih : ∀ y, cut a c P (a+i) y → Star a c r m (duo a c P (a+i) y) →
      Loss a c off (duo a c P (a+i) y)) :
    losesAfter a c P (a+i) := by
  have := s.rd
  have := s.size
  have := s.away
  have := s.cm
  by_cases z : i=0
  · subst i
    exact answer ⟨s.lastB,by unfold D; omega⟩ s.both
  by_cases h : r≤i
  · have := s.highEnd _ h u p
    subst i
    apply answer (y:=a+0) ⟨s.firstB,by unfold D; omega⟩
    rw [swap]; exact s.both
  have k := s.nb
  have g : pop (T a P) 1 r%2=0 := by
    unfold low at k
    rw [Gap.add _ (j:=1) (by omega) (by omega),popSingle (x:=0) (by omega) (by omega)
        s.firstB (by intro t l u _; omega)] at k
    omega
  obtain ⟨j,v,w,q,d,t⟩ : ∃ j, 1≤j ∧ j<r ∧ T a P j ∧ j≠i ∧
        (i=1 ∨ j=1 ∨ ¬T a P 1) := by
    by_cases y : i≠1 ∧ T a P 1
    · exact ⟨1,by omega,by omega,y.2,Ne.symm y.1,.inr (.inl rfl)⟩
    obtain ⟨j,l,w,q,d⟩ := popOther (by omega) (by omega) p g
    exact ⟨j,l,w,q,d,by
      by_cases e : i=1
      · exact .inl e
      exact .inr (.inr (fun u => y ⟨e,u⟩))⟩
  have t1 : T a (cut a c P (a+i)) j := (topMove u (by omega)).mpr ⟨q,d⟩
  have r0 : top a (duo a c P (a+i) (a+j)) 0 :=
    ⟨⟨s.C0,by unfold D; omega⟩,by unfold D; omega⟩
  have n1 : num a (duo a c P (a+i) (a+j))=1 := by
    refine popSingle (by omega) (by omega) r0 ?_
    intro b _ l p
    have := cutB s.toCeiling u p.1
    have := cutB (s.stay _).toCeiling (by omega) p
    by_cases e : b=0
    · exact e
    have := (cDown s.toCeiling p.1.1 (x:=1) (by omega)).1
    rcases t with t|t|t
    · omega
    · omega
    exact False.elim (t this)
  have f := s.sub ((s.stay (a+i)).stay (a+j)) (fun _ u => u.1.1)
    ⟨⟨s.firstB,by unfold D; omega⟩,by unfold D; omega⟩
    ⟨⟨s.lastB,by unfold D; omega⟩,by unfold D; omega⟩
  have := ld s.toRange (by omega) (show T a P i from p)
  have := ld s.toRange w t1
  exact answer t1 (ih _ t1 ⟨f,by unfold duo; rw [intact,intact,s.na],
    by unfold duo; omega,r0,by omega⟩)

theorem star (s : Star a c r m P) : Loss a c off P := by
  refine steps (F:=Star a c r m) s (n:=2*a+r) (fun _ q => q.bound) ?_
  intro Q z x p ih
  by_cases e : x<a
  · exact z.moveA e p ih
  by_cases h : x<2*a
  · obtain ⟨i,rfl⟩ : ∃ i, x=a+i := ⟨x-a,by omega⟩
    exact z.moveB (by omega) p ih
  obtain ⟨i,rfl⟩ : ∃ i, x=2*a+i := ⟨x-2*a,by omega⟩
  exact z.moveC p ih

#print axioms star
end
end Layers
