import IHigh
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Calm.menu (g : Zone a c r d m s) (f : Calm a c d s P)
    (h : x<2*a+s) :
    win a c P x ↔ ∃ t, x=a+(s+t) ∧ 1≤t ∧ t+4≤c ∧ clue a s P t := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  constructor
  · intro k
    have n := f.near g
    have b : a≤x := by
      apply Classical.byContradiction; intro p
      exact n.shut g ⟨x,by omega,k⟩
    have l : a+s<x := by
      apply Classical.byContradiction; intro p
      exact f.safe g ⟨x-a,by omega,by rwa [show a+(x-a)=x by omega]⟩
    have u : x<a+r := by
      apply Classical.byContradiction; intro p
      by_cases v : x<2*a
      · exact ((n.drop g.toShape b k.1 (.inr ⟨by omega,v⟩)).block k.2)
      have e := n.C g (j:=x-2*a) (by omega)
      rw [show 2*a+(x-2*a)=x by omega] at e
      exact e k.2
    refine ⟨x-(a+s),by omega,by omega,by omega,(f.test g (by omega) (by omega)).mp ?_⟩
    rwa [show a+(s+(x-(a+s)))=x by omega]
  rintro ⟨t,rfl,l,u,k⟩
  exact (f.test g l (by omega)).mpr k

theorem Calm.strip (g : Zone a c r d m s) (f : Calm a c d s P)
    (h : ¬hole s (a-3) i) : ∃ x, x<2*a+s ∧ win a c (cut a c P (2*a+s+i)) x := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  unfold hole at h
  obtain ⟨j,v,w⟩ := f.weakDrop g (j:=s+i-a) (by omega) (by omega)
  rw [show 3*a+(s+i-a)=2*a+s+i by omega] at w
  exact ⟨a+j,by omega,w⟩

#print axioms Calm.menu
end
end Isle
