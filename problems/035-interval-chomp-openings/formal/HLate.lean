import HPeel
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

def C (a : Nat) (P : Board) (i : Nat) := P (2*a+i)
def bs (a : Nat) (P : Board) (l u : Nat) := pop (T a P) l u
def cs (a : Nat) (P : Board) (l u : Nat) := pop (C a P) l u

theorem offsetPop (P : Board) (b l u : Nat) :
    pop P (b+l) (b+u)=pop (fun z => P (b+z)) l u := by
  induction u with
  | zero => rw [pop0 (by intro; omega),pop]
  | succ u ih =>
    rw [Nat.add_succ,pop,pop,ih]
    simp only [Nat.add_le_add_iff_left,bit]

theorem lateField (g : Frame a c r d) (f : Ready a c d P) (l : c≤i+1) (h : i<d) :
    Thin a c r d (cut a c P i) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have w := ordinary g f h
  refine ⟨next f.row i,w.2.2,w.2.1,?_,?_⟩
  · intro z v; have := v.2; unfold D at this; omega
  intro y u _
  refine ⟨0,by omega,(before (by omega)).mpr (f.2.1 _ (by omega) (.inl (by omega))),?_⟩
  intro z u p; have := p.2; unfold D at *; omega

theorem late (g : Frame a c r d) (f : Ready a c d P) (l : c≤i+1) (h : i<d) :
    goodAt a c (triple a) P i ↔ bs a P 0 i%2=0 ∧ cs a P (i+1-c) i%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have w := ordinary g f h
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

theorem zero (g : Frame a c r d) (f : Ready a c d P) :
    goodAt a c (triple a) P 0 ↔ bs a P r a%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have w := ordinary g f (i:=0) (by omega)
  have b : pop (cut a c P 0) a (2*a)=bs a P r a := by
    unfold bs T
    rw [←offsetPop]
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro z l u; exact and_congr_right fun _ => by unfold D; omega
  have q (y) (l : a≤y) (p : cut a c P 0 y) : a+r≤y ∧ y<2*a := by
    have := p.2; unfold D at this; omega
  have t : Thin a c r d (cut a c P 0) := by
    refine ⟨next f.row 0,w.2.2,w.2.1,?_,?_⟩
    · intro z p; have := p.2; unfold D at this; omega
    intro y u _
    refine ⟨c-1,by omega,⟨f.2.1 _ (by omega) (.inl (by omega)),by unfold D; omega⟩,?_⟩
    intro z u p; have := q z u p; unfold D; omega
  rw [goodAt,and_iff_right w.1,peel g t,b,pop0 (by
    intro z l h p; have := q z (by omega) p; omega),and_iff_left (by decide)]

#print axioms late
#print axioms zero

end
end EvenH
