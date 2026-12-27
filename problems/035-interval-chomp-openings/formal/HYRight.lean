import HYLeft
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

theorem rightStart (g : Frame a c r d) (_s : YField a c r d P) (z : calm a r d P)
    (l : r≤x) (u : x<a) (p : T a P x)
    (least : ∀ y, r≤y → y<x → ¬T a P y)
    (e : high a r P%2=1) (v : ¬T a P (a-3) ∨ left a P (c-4)%2=0) :
    calm a r d (cut a c P (a+x)) ∧ safe a c r (cut a c P (a+x)) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  constructor
  · intro i h t
    by_cases k : x<r+i
    · exact quietB g z u t.1 h (by omega) k t
    have y := hd (c:=c) g.toRange l u p
    have eq : high a r (cut a c P (a+x))=right a r (cut a c P (a+x)) i := by
      unfold high right
      rw [Gap.add _ (j:=r+i) (by omega) (by omega),
        pop0 (l:=r) (r:=r+i) (fun j hj w q => least j hj (by omega) q.1),Nat.zero_add]
    have := t.1.2; omega
  rcases v with t|t
  · exact .inl fun w => t w.1
  right; right; left
  have eq : left a (cut a c P (a+x)) (c-4)=left a P (c-4) := by
    apply popEq
    intro y _ w; rw [topMove u (by omega),and_iff_left (by omega)]
  rw [eq]; exact t

theorem rightOdd (g : Frame a c r d) (s : YField a c r d P) (z : calm a r d P)
    (endpt : T a P (a-3)) (o : left a P (c-4)%2=1) (v : high a r P%2=0) :
    ∃ x, x<a ∧ T a P x ∧ calm a r d (cut a c P (a+x)) ∧ safe a c r (cut a c P (a+x)) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  obtain ⟨x,l,u,p,n⟩ := popOther (by omega) (by omega) endpt v
  have h := s.lid _ u p
  refine ⟨x,u,p,?_,.inr (.inl (by have := hd g.toRange l u p; omega))⟩
  rintro i hi ⟨_,b,j,m,w,e⟩
  have k : T a (cut a c P (a+x)) (a-3) := (topMove u (by omega)).mpr ⟨endpt,Ne.symm n⟩
  have jh : j=a-3 := by
    have := s.lid _ w.2.1 w.2.2.1.1
    have := Nat.le_of_not_gt (fun y => w.2.2.2 _ y (by omega) k)
    omega
  subst j
  have t := yEnd g s endpt
  refine z (c-4) (by omega) ⟨⟨o,by rw [t.2]⟩,b,_,⟨m.1,m.2.1.1,?_⟩,t.1,e⟩
  intro y k' p'
  have := m.1
  exact m.2.2 _ k' ((topMove u (by omega)).mpr ⟨p',by omega⟩)

end
end EvenH
