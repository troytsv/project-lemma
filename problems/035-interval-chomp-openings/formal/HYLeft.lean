import HYSignature
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

theorem finalLeft (g : Frame a c r d) (h : x<r) (p : T a P x)
    (last : ∀ z, x<z → z<r → ¬T a P z) (t : x<i) (v : i≤r) :
    left a P i=low a r P ∧ left a (cut a c P (a+x)) i+1=low a r P := by
  have := g.wide
  have m : left a P i=low a r P := by
    unfold left low
    rw [Gap.add (T a P) (Nat.zero_le i) v,pop0 (l:=i) (r:=r)
      (fun z u w=> last z (by omega) w),Nat.add_zero]
  refine ⟨m,?_⟩
  rw [←m]
  exact popDrop (Nat.zero_le _) t p (by intro z _ w; exact topMove (by omega) (by omega))

theorem leftRemove (g : Frame a c r d) (s : YField a c r d P) (z : calm a r d P)
    (h : x<r) (p : T a P x) (last : ∀ z, x<z → z<r → ¬T a P z)
    (l : low a r P%2=1 ∨ left a P (c-4)%2=1)
    (v : ¬T a P (a-3) ∨ high a r P%2=1 ∨ left a P (c-4)%2=0) :
    calm a r d (cut a c P (a+x)) ∧ safe a c r (cut a c P (a+x)) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have k : x<a := by omega
  have grow (u : x<c-4) : low a r P%2=1 := by
    have := (finalLeft g h p last u (by omega)).1; omega
  constructor
  · intro i hi e
    have w := shortPair g (s.stay g (Nat.le_add_right a x)) e.1
    by_cases t : x<i
    · have := grow (by omega)
      have := (finalLeft g h p last t (by omega)).2
      have := e.1.1; omega
    exact quietB g z k e.1 hi (by omega) (by omega) e
  rcases v with t|t|t
  · exact .inl fun y => t y.1
  · exact .inr (.inl (by rw [(ld g.toRange h p).2]; exact t))
  right; right; left
  have le : c-4≤x := by
    apply Nat.le_of_not_gt; intro hl
    have := grow hl; have := (finalLeft g h p last hl (by omega)).1; omega
  have eq : left a (cut a c P (a+x)) (c-4)=left a P (c-4) := by
    apply popEq
    intro y _ w; rw [topMove k (by omega),and_iff_left (by omega)]
  rw [eq]; exact t

theorem leftPoint (g : Frame a c r d)
    (e : low a r P%2=1 ∨ left a P (c-4)%2=1) :
    ∃ x, x<r ∧ T a P x ∧ ∀ z, x<z → z<r → ¬T a P z := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have w := Gap.add (T a P) (Nat.zero_le (c-4)) (show c-4≤r by omega)
  unfold low left at e
  obtain ⟨x,_,h,p,l⟩ := Gap.popmax (show pop (T a P) 0 r≠0 by omega)
  exact ⟨x,h,p,l⟩

end
end EvenH
