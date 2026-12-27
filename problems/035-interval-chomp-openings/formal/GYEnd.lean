import GYRepair
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem middleEnd (g : F a c r d m s) (f : Full a c d P)
    (u : ∀ j, j<m-1 → T a P j) (v : ∀ j, r≤j → j<a-2 → T a P j) :
    win a c d m P (a-2) ↔ bs a P 0 (a-2)%2=0 ∧ cs a P (r-2) (a-2)%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  let Q := cut a c P (a-2)
  have h : Stage a c r d Q := Ystart g f
  have b : bs a Q 0 a=bs a P 0 (a-2) := by
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro j l k; exact and_congr_right fun _=>by unfold D; omega
  have t : cs a Q 0 a=cs a P (r-2) (a-2) := by
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro j l k; exact and_congr_right fun _=>by unfold D; omega
  have lf (i) (w : i≤m-1) : left a Q i=i := by
    unfold left
    rw [popfull (fun j _ l=>show T a Q j from ⟨u _ (by omega),by unfold D; omega⟩),Nat.sub_zero]
  have bf (i) (w : i<m-1) : right a r Q i=a-2-(r+i) := by
    have z : right a r Q i=pop (fun _=>True) (r+i) (a-2) := by
      apply Gap.intervalPop _ _ (by omega) (by omega)
      intro j l k
      exact ⟨fun p=>⟨True.intro,l,h.far _ k p⟩,
        fun p=>⟨v _ (by omega) p.2.2,by have := p.2.2; unfold D; omega⟩⟩
    rw [z,popfull (fun _ _ _=>True.intro)]
  have e : left a Q (m-1)%2=0 := by rw [lf _ (by omega)]; omega
  have z : hush a c d m Q := by
    intro i l p
    obtain ⟨k,j,s⟩ := h.alert g l p
    have := lf i k
    have := bf i (by omega); omega
  rw [win,goodAt,and_iff_right (f.2.1 _ (by omega) (.inr (by omega))),←b,←t]
  constructor
  · intro w
    apply Classical.byContradiction; intro y
    obtain ⟨j,p,q⟩ := h.repair g z (by omega)
    exact (recursion.mp w).2 ⟨_,p,shelterLoss g q⟩
  exact fun p=>shelterLoss g ⟨h,z,e,p⟩

#print axioms middleEnd

end
end EvenG
