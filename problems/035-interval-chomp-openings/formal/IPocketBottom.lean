import IRepair
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem bottomTwo (l : x<a) (u : y<a) (p : P x) (v : cut a c P x y)
    (e : bot a P%2=0) : bot a (duo a c P x y)%2=0 := by
  have := bd u v c; have := bd l p c; unfold duo; omega

theorem Pocket.leftClear (g : Shape a c r d m) (f : Pocket a c r d i P)
    (l : x<i) (p : P x) (u : y<i ∨ i=1 ∧ y=m) (v : cut a c P x y)
    (w : x=0 ∨ y=0) (e : Layers.right a r P i%2=0) :
    lose a c (duo a c P x y) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have := f.early
  have h (z) (q : a≤z) (k : duo a c P x y z) : a+r+i≤z ∧ z<2*a := by
    rw [duo_eq] at k
    have := f.slot g q k.1; have := k.2; unfold Gone D at this; omega
  have b := bottomTwo (a:=a) (by omega) (by omega) p v f.level
  apply pairLoss g.toRange _ _ b
  · by_cases w1 : y=m
    · unfold Isle.above; rw [pop0 (by
        intro z t j q; have := h z t q; exact q.2 (by unfold D; omega))]
    unfold Layers.right T at e; rw [←offsetPop] at e
    have z : Isle.above a (duo a c P x y)=pop P (a+(r+i)) (a+a) := by
      apply Gap.intervalPop _ _ (by omega) (by omega)
      intro j t b; rw [duo_eq]
      refine ⟨fun r=>⟨r.1,by have := h j t ((duo_eq ..).mpr r); omega⟩,
        fun r=>⟨r.1,?_⟩⟩
      have := r.2; unfold Gone D; omega
    rw [z]; exact e
  · intro z q; by_cases w1 : a≤z
    · exact (h z w1 q).2
    omega
  intro z t q; have := h _ t q
  refine ⟨m,by omega,((f.row.next x).next y).2.2 _ q _ (.inl (by omega)) (by unfold D; omega),?_⟩
  intro j t k; have := h j t k; unfold D; omega

theorem Pocket.rightClear (g : Shape a c r d m) (f : Pocket a c r d i P)
    (l : i<x) (h : x<a) (p : P x) (u : y=m ∨ y=2*m) (v : cut a c P x y)
    (w : x=2*m ∨ y=2*m) (e : left a P i%2=0) :
    lose a c (duo a c P x y) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have := f.early
  have z (j) (q : duo a c P x y j) : j<a+i := by
    by_cases r1 : a≤j
    · rw [duo_eq] at q
      have := f.slot g r1 q.1; have := q.2; unfold Gone D at this; omega
    omega
  refine pairLoss g.toRange (fun j q=>by have := z _ q; omega) ?_
    (bottomTwo h (by omega) p v f.level) ?_
  · intro j t q
    refine ⟨0,by omega,((f.row.next x).next y).2.2 _ q _ (.inl (by omega))
      (by have := z _ q; unfold D; omega),?_⟩
    intro j _ k; have := z j k; unfold D; omega
  unfold left T at e
  rw [←offsetPop] at e
  have k : Isle.above a (duo a c P x y)=pop P (a+0) (a+i) := by
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro j t b
    rw [duo_eq]
    refine ⟨fun r=>⟨r.1,by have := z j ((duo_eq ..).mpr r); omega⟩,
      fun r=>⟨r.1,?_⟩⟩
    have := r.2; unfold Gone D; omega
  rw [k]; exact e
end
end Isle
