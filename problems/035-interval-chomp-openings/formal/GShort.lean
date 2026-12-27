import GWeaveEnds
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem fabricLoss (g : F a c r d m s) (h : fabric a c r d m P) :
    lost a c d m P := by
  obtain ⟨t,v,w,b⟩ := h
  refine closeFamily (I:=fabric a c r d m) ⟨t,v,w,b⟩ ⟨_,b.small⟩ ?_ ?_
  · rintro Q ⟨_,_,_,f⟩; exact f.calm g
  rintro Q ⟨t,v,w,f⟩ x p
  by_cases h : a≤x
  · exact False.elim (f.noUpper g h p)
  by_cases l : x<t
  · exact f.lowAttack g l p
  by_cases k : x≤v
  · exact f.idle g p.1 (by omega) k
  rcases f.row.1 x p.1 with low|high
  · exact f.roll g (by omega) (by omega) p
  exact f.trimEnd g high (by omega) p

theorem shortLoss (g : F a c r d m s) (l : 1≤i) (u : i<m) (e : d=2*m → i<m-1)
    (f : GRow a c d P) (k : ∀ z, P z → z<2*a)
    (h : bot a P%2=0) (b : ∀ j, j<a → (T a P j ↔ 1≤j ∧ j<i ∨ r+i≤j))
    (en : ends a m m P) (q : P (d-m-1)) :
    lost a c d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  by_cases v : i%2=0
  · refine fabricLoss g ⟨i,i,m,f,k,by unfold limits; omega,?_,en,by omega⟩
    intro j h
    rw [b _ h]; unfold strip; omega
  have y : Lane a c r d m i P := ⟨f,k,u,by
    intro j k p; have := (b j k).mp p; omega⟩
  refine laneEven g y (shut (by omega) (by omega) q) ⟨h,?_,?_⟩
  · have s0 : low a r P=pop (fun _=>True) 1 i := by
      apply Gap.intervalPop _ _ (by omega) (by omega)
      intro j _ k; rw [b _ (by omega)]; simp only [true_and]; omega
    rw [s0,popfull (fun _ _ _=>True.intro)]; omega
  have s0 : high a r P=pop (fun _=>True) (r+i) a := by
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro j l k; rw [b _ k]; simp only [true_and]; omega
  rw [s0,popfull (fun _ _ _=>True.intro)]; omega

#print axioms fabricLoss

end
end EvenG
