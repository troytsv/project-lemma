import EvenReserved
namespace EvenBase
open Interval
noncomputable section
variable {a c k d i j r t x y z n : Nat} {P Q : Board}

def endRange (a c k : Nat) (P : Board) := pop P (4*a+k+1-c) (4*a+k-1)

theorem align (g : Grid a c k d) (edge : t+1=k) :
    tail a c t (cut a c P (X a k))=endRange a c k P := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par
  unfold endRange tail
  rw [show 4*a+k-1=4*a+t by omega]
  apply Gap.intervalPop _ _ (by omega) (Nat.le_refl _)
  intro z h u
  exact and_congr_right fun _ => by unfold D X; omega

theorem atEdge (g : Grid a c k d) (f : base a c k P) (edge : t+1=k) :
    goodAt a c off (cut a c P (X a k)) (2*a+t) ↔ endRange a c k P%2=0 := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par
  have r : d≤t ∧ t<k := by omega
  have s := beginCore g f (t:=t) (by omega) (.inr (by omega))
  have q := Core.keep g s (x:=X a k) (.inl (.inl rfl))
  obtain ⟨_,u,w⟩ := base.exposed g f r
  let B := cut a c P (2*a+t)
  have u' : cut a c B (X a k) (Y a) := ⟨u,by unfold D X Y; omega⟩
  have w' : cut a c B (X a k) (Z a t) := ⟨w,by unfold D Z X; omega⟩
  have p : cut a c P (X a k) (2*a+t) :=
    ⟨base.high g f (by omega) (by omega),by unfold D X; omega⟩
  rw [goodAt,and_iff_right p,
    show cut a c (cut a c P (X a k)) (2*a+t) = cut a c B (X a k) from swapped ..,
    Core.loss g q r.2,bit0 gone,bit1 u',ite_eq_left edge,bit1 w',
    align g edge,preserve]
  omega
  where
  preserve : endRange a c k (cut a c P (2*a+t))=endRange a c k P := by
    have := g.row; have := g.left; have := g.four; have := g.wide
    have := g.even; have := g.par
    apply popEq; intro z m n
    exact and_iff_left (by unfold D; omega)

theorem noMiddle (g : Grid a c k d) (f : base a c k P)
    (r : d≤t ∧ t+1<k) (o : t%2=1) :
    ¬goodAt a c off (cut a c P (X a k)) (2*a+t) := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par
  rintro ⟨_,v⟩
  have w := middleXY g f r o
  have p := (base.exposed g f (show d≤t ∧ t<k by omega)).2.1
  change Loss a c off (duo a c P _ _) at v
  rw [swapped] at v
  exact (recursion.mp v).2 ⟨Y a,⟨p,by unfold D X Y; omega⟩,w⟩

theorem noXY (g : Grid a c k d) (f : base a c k P) :
    ¬goodAt a c off (cut a c P (X a k)) (Y a) := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par
  rintro ⟨_,v⟩
  have w := middleXY g f (t:=d) (by omega) (by omega)
  have p := base.high (x:=2*a+d) g f (by omega) (by omega)
  refine (recursion.mp v).2 ⟨2*a+d,⟨⟨p,by unfold D X; omega⟩,by unfold D Y; omega⟩,?_⟩
  change Loss a c off (duo a c (cut a c P _) _ _)
  rw [swapped]
  have e : cut a c (cut a c P (X a k)) (2*a+d) =
      cut a c (cut a c P (2*a+d)) (X a k) := swapped ..
  unfold duo; rw [e]; exact w

end
end EvenBase
