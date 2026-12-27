import GImmediate
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem outside (g : F a c r d m s) (f : Full a c d P) (h : T a P 0)
    (w : ∀ j, r+1≤j → j<a-1 → T a P j) (k : x=a-3 ∨ x=a-1) :
    win a c d m (cut a c P x) 1 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have p := tipsFull g f (x:=x) (by omega) (by omega)
  have v : cut a c P x 1 := (before (by omega)).mpr (headA g f (by omega))
  have e : bot a (duo a c P x 1)%2=1 := by
    have := bottom g f; have := bd (a:=a) (by omega) p c
    have := bd (a:=a) (by omega) v c; unfold duo; omega
  have u : ∀ z, duo a c P x 1 z → z<2*a := by
    intro z t; have := t.1.2; have := t.2; unfold D at *; omega
  have eq (j) (l : j<a) :
      T a (duo a c P x 1) j ↔ j=0 ∨ r+1≤j ∧ j<x := by
    refine ⟨fun t=>?_,fun t=>⟨⟨?_,by unfold D; omega⟩,by unfold D; omega⟩⟩
    · have := t.1.2; have := t.2; unfold D at *; omega
    rcases t with rfl|t
    · exact h
    exact w j t.1 (by omega)
  have k0 (j) (l : a-3≤j) (u : j<a) :
      duo a c P x 1 j ↔ j≠x :=
    ⟨fun p e=>p.1.2 (.inl (by omega)),fun n=>
      ⟨⟨tipsFull g f l u,by unfold D; omega⟩,by unfold D; omega⟩⟩
  unfold duo at eq k0
  refine ⟨v,fabricLoss g ⟨1,1,x-r,((row f).cutAt (by omega)).cutAt (by omega),
    u,by unfold limits; omega,?_,?_,e⟩⟩
  · intro j l; rw [eq _ l]; unfold strip; omega
  unfold ends
  rw [k0 _ (by omega) (by omega),k0 _ (by omega) (by omega),k0 _ (by omega) (by omega)]
  rcases k with k|k
  · exact .inr (.inr (.inr (by omega)))
  exact .inr (.inr (.inl (by omega)))

#print axioms outside
#print axioms shortPair
#print axioms noB0

end
end EvenG
