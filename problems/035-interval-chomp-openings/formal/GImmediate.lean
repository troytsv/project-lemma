import GShort
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem tipsFull (_g : F a c r d m s) (f : Full a c d P) (l : a-3≤x) (h : x<a) :
    P x := by
  exact f.2.1 _ h (.inr l)

theorem shortPair (g : F a c r d m s) (f : Full a c d P) (l : 1≤i) (u : i<m)
    (e : d=2*m → i<m-1) (v : ∀ j, j<i → T a P j)
    (w : ∀ j, r+i≤j → j<a → T a P j) :
    win a c d m (cut a c P i) a := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have z := anyHead g f (i:=i) (by omega)
  refine ⟨⟨v 0 l,by unfold D; omega⟩,shortLoss g l u e
    (((row f).cutAt (by omega)).cutAt (by omega)) ?_ ?_ ?_ ?_ ?_⟩
  · intro y p; have := p.1.2; have := p.2; unfold D at *; omega
  · exact (congrArg (fun n=>n%2) (intact (a:=a) (P:=cut a c P i) 0 c)).trans z.2.1
  · intro j h
    refine ⟨fun p=>?_,fun t=>?_⟩
    · have := p.1.2; have := p.2; unfold D at *; omega
    refine ⟨⟨?_,by unfold D; omega⟩,by unfold D; omega⟩
    exact t.elim (fun q=>v _ q.2) (fun q=>w _ q h)
  · have y (k) (h1 : a-3≤k) (h2 : k<a) := (before (a:=a) (c:=c)
        (P:=cut a c P i) h2).mpr ((hkeep (by omega) h2).mpr ⟨tipsFull g f h1 h2,by omega⟩)
    exact .inl ⟨rfl,y _ (by omega) (by omega),y _ (by omega) (by omega),y _ (by omega) (by omega)⟩
  exact (before (by omega)).mpr
    ⟨headA g f (by omega),by unfold D; omega⟩

theorem noB0 (g : F a c r d m s) (f : Full a c d P) (h : ¬T a P 0)
    (w : ∀ j, r+1≤j → j<a → T a P j) :
    win a c d m P 1 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have z := anyHead g f (i:=1) (by omega)
  refine ⟨z.1,shortLoss (i:=1) g (by omega) (by omega) (by omega) ((row f).cutAt (by omega))
    ?_ z.2.1 ?_ ?_ ?_⟩
  · intro y p
    have t : y≠2*a := by
      intro ee; apply h
      exact f.2.2 _ p.1 _ (.inr (by omega)) (by unfold D; omega)
    have := p.2; unfold D at this; omega
  · intro j u
    refine ⟨fun p=>?_,fun t=>⟨w _ (by omega) u,by unfold D; omega⟩⟩
    have q : j≠0 := by rintro rfl; exact h p.1
    have := p.2; unfold D at this; omega
  · have y (k) (h1 : a-3≤k) (h2 : k<a) : cut a c P 1 k :=
      ⟨tipsFull g f h1 h2,by unfold D; omega⟩
    exact .inl ⟨rfl,y _ (by omega) (by omega),y _ (by omega) (by omega),y _ (by omega) (by omega)⟩
  exact ⟨headA g f (by omega),by unfold D; omega⟩

end
end EvenG
