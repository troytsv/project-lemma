import GY
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def hush (a c d m : Nat) (P : Board) :=
  ∀ i, i≤d+1 → ¬win a c d m P i

theorem Stage.alert (g : F a c r d m s) (f : Stage a c r d P) (l : i≤d+1)
    (p : win a c d m P i) : i≤m-1 ∧ left a P i%2=1 ∧
      (i=m-1 ∨ right a r P i%2=1) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.even
  have := bd (a:=a) (by omega) p.1 c
  have h := (recursion.mp p.2).2
  by_cases u : i<m
  · obtain ⟨b,lp,rp⟩ := f.after g u
    have e : left a P i%2=1 := by
      apply Classical.byContradiction; intro j
      have w := (hkeep (a:=a) (x:=i) (c:=c) (by omega) (by show d+1<a; omega)).mpr
        (show P (d+1) ∧ d+1≠i from ⟨f.base _ (by omega),by omega⟩)
      exact h ⟨_,east g b w (by omega) (by omega)⟩
    refine ⟨by omega,e,?_⟩
    by_cases k : i=m-1
    · exact .inl k
    right; apply Classical.byContradiction; intro t
    refine h ⟨_,west g b (b.zero g (by omega)) (by omega) (by omega) ?_⟩
    exact shut (i:=m-1) (by omega) (by omega)
      ⟨⟨f.base _ (by omega),by unfold D; omega⟩,by unfold D; omega⟩
  apply False.elim; apply h
  have q : cut a c P i 0 := ⟨f.base _ (by omega),by unfold D; omega⟩
  have := bd (a:=a) (by omega) q c
  refine ⟨0,q,(bareG g ?_).mpr ⟨?_,by omega⟩⟩
  · intro z p
    have := f.clear g l z p.1; have := p.1.2; have := p.2
    unfold D at *; omega
  exact shut (i:=m-1) (by omega) (by omega)
    ⟨⟨f.base _ (by omega),by unfold D; omega⟩,by unfold D; omega⟩

theorem Stage.replyEnd (g : F a c r d m s) (f : Stage a c r d P)
    (e : left a P (m-1)%2=0) (l : a-3≤x) (h : x<a) (p : P x) :
    win a c d m (cut a c P x) (m-1) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have z := f.after g (i:=m-1) (by omega)
  have b := (z.1.smallStep x).lowOnly g (by
    intro j k u t
    have := f.far _ u t.1.1; have := t.1.2; unfold D at this; omega)
  have v : low a r (duo a c P (m-1) x)=left a P (m-1) := by
    rw [←z.2.1]
    unfold low duo; apply popEq
    intro j _ t; rw [hitLow g.toRange h t]; exact and_iff_left (by omega)
  have w := f.base (m-1) (by omega)
  have y : cut a c P (m-1) x := (hkeep (by omega) h).mpr ⟨p,by omega⟩
  have := f.even; have := bd (a:=a) (by omega) w c; have := bd h y c
  refine ⟨(before (by omega)).mpr w,?_⟩
  change lost a c d m (duo a c P x (m-1)); rw [swapped]
  refine armEven g b.1 ?_ (by unfold duo; omega) (by unfold duo; rw [b.2.trans v]; exact e)
  intro j
  have u : leftN m (duo a c P (m-1) x)=m-1 := by
    unfold leftN; rw [popfull (by
      intro z _ k; exact (before (by omega)).mpr ((before k).mpr (f.base z (by omega)))),Nat.sub_zero]
  have t := (bellIff.mp j).1; omega

end
end EvenG
