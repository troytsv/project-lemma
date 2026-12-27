import GSafe
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}
theorem lateField (g : F a c r d m s) (f : Full a c d P) (l : c≤i+1) (h : i≤d+1) :
    Peeling a c r d m (cut a c P i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big; have := g.step; have := g.room
  have := g.even; have := g.dEven; have := g.par
  have w := anyHead g f h
  refine ⟨(row f).cutAt (x:=i) (by omega),w.2.2,w.2.1,?_,?_⟩
  · intro z v; have := v.2; unfold D at this; omega
  refine cleaner (i:=0) g ((before (by omega)).mpr (headA g f (by omega))) (by omega)
    ⟨1,by omega,by omega,(before (by omega)).mpr (headA g f (by omega))⟩ ?_ ?_
  · intro z u p; have := p.2; unfold D at *; omega
  exact fun _ h' _ _=>lateSafe g f (by omega) h h'

theorem late (g : F a c r d m s) (f : Full a c d P) (l : c≤i+1) (h : i≤d+1) :
    goodAt a c (bell d m) P i ↔ bs a P 0 i%2=0 ∧ cs a P (i+1-c) i%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big; have := g.step; have := g.room
  have := g.even; have := g.dEven; have := g.par
  have w := anyHead g f h
  have b : pop (cut a c P i) a (2*a)=bs a P 0 i := by
    unfold bs T
    rw [←offsetPop]
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro z l u; exact and_congr_right fun _ => by unfold D; omega
  have q : pop (cut a c P i) (2*a) (2*a+r)=cs a P (i+1-c) i := by
    unfold cs C
    rw [←offsetPop]
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro z l u; exact and_congr_right fun _ => by unfold D; omega
  rw [goodAt,and_iff_right w.1,peel g (lateField g f l h),b,q]

theorem zero (g : F a c r d m s) (f : Full a c d P) :
    goodAt a c (bell d m) P 0 ↔ bs a P r a%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big; have := g.step; have := g.room
  have := g.even; have := g.dEven; have := g.par
  have w := anyHead g f (i:=0) (by omega)
  have b : pop (cut a c P 0) a (2*a)=bs a P r a := by
    unfold bs T
    rw [←offsetPop]
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro z l u; exact and_congr_right fun _ => by unfold D; omega
  have q (y) (l : a≤y) (p : cut a c P 0 y) : a+r≤y ∧ y<2*a := by
    have := p.2; unfold D at this; omega
  have t : Peeling a c r d m (cut a c P 0) := by
    refine ⟨(row f).cutAt (x:=0) (by omega),w.2.2,w.2.1,?_,?_⟩
    · intro z p; have := p.2; unfold D at this; omega
    refine cleaner (i:=d+1) g
      ⟨headA g f (by omega),by unfold D; omega⟩ (by omega)
      ⟨1,by omega,by omega,headA g f (by omega),by unfold D; omega⟩ ?_ ?_
    · intro z u p; have := q z u p; unfold D; omega
    exact fun _ _ _ _=>endOff fun t=>t.2 (.inl rfl)
  rw [goodAt,and_iff_right w.1,peel g t,b,pop0 (by
    intro z l h p; have := q z (by omega) p; omega),and_iff_left (by decide)]


#print axioms late
#print axioms zero

end
end EvenG
