import IRestore
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def right (a r : Nat) (P : Board) := ∀ z, a<z → P z → a+r≤z ∧ z<2*a

theorem Peak.rightOnly (g : Shape a c r d m) (f : Peak a c r d b P) : right a r P := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  intro z v p; have := f.cap _ v p; have := f.kind; omega

theorem right.next (k : right a r P) (x c) : right a r (cut a c P x) :=
  fun z v p=>k z v p.1

theorem rightLoss (g : Shape a c r d m) (f : Row a c d P) (k : right a r P)
    (na : ¬P a) (w : bot a P%2=0) (v : tc a P%2=0) : lose a c P := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have z (j) (u : a≤j) (p : P j) : a+r≤j ∧ j<2*a :=
    k j (by have : j≠a := fun h=>na (h ▸ p); omega) p
  refine pairLoss g.toRange ?_ ?_ w ?_
  · intro j p; by_cases h : a≤j
    · exact (z j h p).2
    omega
  · intro j u p; have := z _ u p
    refine ⟨m,by omega,f.2.2 _ p _ (.inl (by omega)) (by unfold D; omega),?_⟩
    intro y l s; have := z _ l s; unfold D; omega
  unfold above
  rw [Gap.add _ (j:=a+1) (by omega) (by omega),bitPop,bit0 na,Nat.zero_add]
  exact v

theorem rightZero (g : Shape a c r d m) (f : Row a c d P) (k : right a r P)
    (p : P 0) (w : bot a P%2=1) (v : tc a P%2=0) : win a c P 0 := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have u := bd (a:=a) (by omega) p c
  refine ⟨p,rightLoss g (f.next _) (k.next _ _) (fun h=>h.2 (by unfold D; omega)) (by omega) ?_⟩
  have z : tc a (cut a c P 0)=tc a P := by
    apply popEq; intro y l h
    exact ⟨fun q=>q.1,fun q=>⟨q,by have := k y l q; unfold D; omega⟩⟩
  rw [z]; exact v

theorem rightA (g : Shape a c r d m) (f : Row a c d P) (k : right a r P)
    (p : P a) (w : bot a P%2=0) (v : tc a P%2=0) : win a c P a := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  refine ⟨p,rightLoss g (f.next _) (k.next _ _) (fun h=>h.2 (.inl rfl)) ?_ ?_⟩
  · rw [under (by omega)]; exact w
  unfold tc
  rw [popEq (P:=cut a c P a) (Q:=P) (by intro z l u; exact and_iff_left (by unfold D; omega))]
  exact v

end
end Isle
