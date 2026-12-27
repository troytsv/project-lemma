import EvenCounts
import Pairs
namespace EvenBase
open Interval
noncomputable section
variable {a c k d i j r t x y z n : Nat} {P Q : Board}

theorem base.exposed (g : Grid a c k d) (f : base a c k P) (range : d≤t ∧ t<k) :
    cut a c P (2*a+t) (X a k) ∧ cut a c P (2*a+t) (Y a) ∧
      cut a c P (2*a+t) (Z a t) := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par
  unfold X Y Z
  refine ⟨⟨base.high g f (by omega) (by omega),?_⟩,
    ⟨base.high g f (by omega) (by omega),?_⟩,
    ⟨base.high g f (by omega) (by omega),?_⟩⟩ <;> unfold D <;> omega

theorem primary (g : Grid a c k d) (f : base a c k P) (range : d≤t ∧ t<k)
    (form : t%2=1) :
    goodAt a c off P (2*a+t) ↔ t+1<k ∧ tail a c t P%2=0 := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par
  have s := beginCore g f ⟨range.1,by omega⟩ (.inr form)
  obtain ⟨u,v,w⟩ := base.exposed g f range
  rw [goodAt,and_iff_right (base.high g f (by omega) (by omega)),
    Core.loss g s range.2,bit1 u,bit1 v,bit1 w,preserveTail g]
  split <;> omega

theorem noY (g : Grid a c k d) (range : d≤t ∧ t<k) :
    tail a c t (cut a c P (Y a))=0 := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par
  apply pop0; intro z u v p
  exact p.2 (by unfold D Y; omega)

theorem gone : ¬cut a c P x x := fun p => p.2 (.inl rfl)

theorem endY (g : Grid a c k d) (f : base a c k P) (edge : t+1=k) :
    goodAt a c off (cut a c P (Y a)) (2*a+t) := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par
  have r : d≤t ∧ t<k := by omega
  have s := beginCore g f (t:=t) (by omega) (.inr (by omega))
  have q := Core.keep g s (x:=Y a) (.inl (.inr (.inl rfl)))
  obtain ⟨u,_,w⟩ := base.exposed g f r
  let B := cut a c P (2*a+t)
  have u' : cut a c B (Y a) (X a k) := ⟨u,by unfold D X Y; omega⟩
  have w' : cut a c B (Y a) (Z a t) := ⟨w,by unfold D Z Y; omega⟩
  refine ⟨⟨base.high g f (by omega) (by omega),by unfold D Y; omega⟩,?_⟩
  rw [show cut a c (cut a c P (Y a)) (2*a+t) = cut a c B (Y a) from swapped ..,
      Core.loss g q r.2,bit1 u',bit0 gone,ite_eq_left edge,bit1 w',noY g r]
  decide

theorem middleXY (g : Grid a c k d) (f : base a c k P)
    (range : d≤t ∧ t+1<k) (form : t%2=1) :
    Loss a c off (cut a c (cut a c (cut a c P (2*a+t)) (X a k)) (Y a)) := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par
  have s := beginCore g f (t:=t) (by omega) (.inr form)
  have v := Core.keep g s (x:=X a k) (.inl (.inl rfl))
  have q := Core.keep g v (x:=Y a) (.inl (.inr (.inl rfl)))
  rw [Core.loss g q (by omega),bit0 (fun w => gone w.1),bit0 gone,
    ite_eq_right (show t+1≠k by omega),noY g (by omega)]
  decide

end
end EvenBase
