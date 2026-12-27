import EvenSpecial
namespace EvenBase
open Interval
noncomputable section
variable {a c k d i j r t x y z n : Nat} {P Q : Board}

theorem xWin (g : Grid a c k d) (f : base a c k P)
    (odd : endRange a c k P%2=1) (absent : ¬P (4*a+k-1)) :
    goodAt a c off P (X a k) := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par
  have s := beginCore g f (t:=k) (by omega) (.inl rfl)
  refine ⟨base.high g f (by unfold X; omega) (by unfold X; omega),
    recursion.mpr ⟨fun v => v,?_⟩⟩
  rintro ⟨x,u,w⟩
  rcases Core.available g s (x:=x) ⟨u,w⟩ with v|v|⟨_,t,l,h,o,rfl⟩
  · rcases v with rfl|rfl|⟨e,_⟩
    · exact gone u
    · exact noXY g f ⟨u,w⟩
    omega
  · unfold strip at v
    have h : x<4*a+k-1 := by
      have ne : x≠4*a+k-1 := by rintro rfl; exact absent u.1
      omega
    have q := popDrop (l:=4*a+k+1-c) (r:=4*a+k-1) (Q:=cut a c P x) v.1 h u.1
      (by intro z lo hi; exact and_congr_right fun _ => by unfold D; omega)
    have e := (atEdge g (f.cutAt (x:=x) (by omega)) (t:=k-1) (by omega)).mpr
      (by unfold endRange at *; omega)
    change Loss a c off (duo a c P _ _) at w
    rw [swapped] at w
    exact answer e w
  by_cases r : t+1=k
  · have := (atEdge g f r).mp ⟨u,w⟩
    omega
  exact noMiddle g f (by omega) o ⟨u,w⟩

theorem xLaw (g : Grid a c k d) (f : base a c k P) :
    goodAt a c off P (X a k) ↔ endRange a c k P%2=1 ∧ ¬P (4*a+k-1) := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par
  refine ⟨?_,fun ⟨h,u⟩ => xWin g f h u⟩
  rintro ⟨_,w⟩
  have h : endRange a c k P%2=1 := by
    have v := mt (atEdge (t:=k-1) g f (by omega)).mpr
      (fun y => answer y w)
    omega
  refine ⟨h,?_⟩
  intro p
  have e := (xWin g (f.cutAt (x:=4*a+k-1) (by omega)) (by
    unfold endRange
    rw [show pop (cut a c P (4*a+k-1)) (4*a+k+1-c) (4*a+k-1)=endRange a c k P by
      apply popEq; intro z m n; exact and_iff_left (by unfold D; omega)]
    exact h) gone).2
  change Loss a c off (duo a c P _ _) at e
  rw [swapped] at e
  exact (recursion.mp w).2 ⟨_,⟨p,by unfold D X; omega⟩,e⟩

#print axioms xLaw

end
end EvenBase
