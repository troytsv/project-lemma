import HBandEven
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

theorem firstA (g : Frame a c r d) (f : Ready a c d P) (p : ¬T a P 0)
    (top : ∀ j, r+1≤j → j<a → T a P j) :
    goodAt a c (triple a) P 1 := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have w := ordinary g f (i:=1) (by omega)
  have absent : ¬P (a+0) := p
  have miss : ¬P (2*a) :=
    fun q=>absent (f.2.2 _ q _ (.inr (by omega)) (by unfold D; omega))
  have eq (z) (l : a≤z) : cut a c P 1 z ↔ a+(r+1)≤z ∧ z<2*a := by
    constructor
    · intro t
      have n : z≠a+0 := fun v=>absent (v ▸ t.1)
      have y : z≠2*a := fun v=>miss (v ▸ t.1)
      have := t.2; unfold D at this; omega
    intro t
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    exact ⟨top j (by omega) (by omega),by unfold D; omega⟩
  have t : Thin a c r d (cut a c P 1) := by
    refine ⟨next f.row 1,w.2.2,w.2.1,?_,?_⟩
    · intro z q; have := q.2; unfold D at this; omega
    intro y u _
    refine ⟨c-1,by omega,⟨f.2.1 _ (by omega) (.inl (by omega)),by unfold D; omega⟩,?_⟩
    intro z u q; have := (eq z u).mp q; unfold D; omega
  refine ⟨w.1,(peel g t).mpr ⟨?_,?_⟩⟩
  · rw [Gap.add _ (j:=a+(r+1)) (by omega) (by omega),
      pop0 (fun z l k p=>by have := (eq z l).mp p; omega),
      popfull (fun z l k=>(eq z (by omega)).mpr ⟨l,k⟩)]; omega
  rw [pop0 (by intro z l h p; have := (eq z (by omega)).mp p; omega)]

theorem shortEven (g : Frame a c r d) (wide : 4*c≤a+4) (f : Ready a c d P)
    (l : 2≤i) (u : i<c-1) (e : i%2=0) (lowB : ∀ j, j<i → T a P j)
    (top : ∀ j, r+i≤j → j<a → T a P j) (peak : cs a P 0 i%2=0) :
    ¬goodAt a c (triple a) P i := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have t : left a (cut a c P i) i=i := by
    unfold left; rw [popfull (fun j _ h => (hitLow g.toRange (by omega) (by omega)).mpr
      ⟨lowB _ h,h⟩)]; omega
  have z : right a r (cut a c P i) i=a-(r+i) := by
    unfold right; rw [popfull (fun j v h=>
      (hitHigh g.toRange (by omega) (by omega) (by omega) h).mpr ⟨top _ v h,by omega⟩)]
  have eq : cs a (cut a c P i) 0 i=cs a P 0 i := by
    apply popEq; intro j _ h; exact and_iff_left (by unfold D; omega)
  exact fun w=>oddBand g wide (shortBand g f l u) (.inr ⟨by omega,by omega⟩) w.2

theorem shortFail (g : Frame a c r d) (wide : 4*c≤a+4) (f : Ready a c d P)
    (l : 0<i) (u : i<c-1) (lowB : ∀ j, j<i → T a P j)
    (top : ∀ j, r+i≤j → j<a → T a P j) (peak : i%2=0 → cs a P 0 i%2=0) :
    ¬goodAt a c (triple a) P i := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  by_cases o : i%2=1
  · have t := (endPair g f (x:=a-1) (by omega) (by omega) (by omega) o (by omega)
      lowB (fun j v h=>top j v (by omega))).2
    exact fun w=>(recursion.mp w.2).2 ⟨_,t⟩
  exact shortEven g wide f (by omega) u (by omega) lowB top (peak (by omega))

#print axioms shortFail
#print axioms firstA

end
end EvenH
