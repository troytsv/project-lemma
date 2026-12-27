import GEdge
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def flank (a m : Nat) (P : Board) := pop P a (a+m-1)
theorem asArm (g : F a c r d m s) (f : GRow a c d P)
    (w : ∀ z, a≤z → P z → z<a+m-1) :
    Arm a c r d m true P ∧ nUpper a P=flank a m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨⟨f,?_,fun z h t=>show z<a+(m-1) from by have := w _ h t; omega⟩,?_⟩
  · intro z p
    by_cases v : a≤z
    · have := w _ v p; omega
    omega
  unfold nUpper flank
  rw [Gap.add _ (j:=a+m-1) (by omega) (by omega),pop0 (l:=a+m-1)
    (fun z u _ p=>by have := w _ (by omega) p; omega),Nat.add_zero]

theorem Edge.cross (g : F a c r d m s) (f : Edge a c d m P)
    (o : flank a m P%2=1) : win a c d m P (a-3) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have t := f.on (a-3) (by omega) (.inr (by omega)) (by omega)
  have e := bd (a:=a) (by omega) t c
  have k := f.botEq
  obtain ⟨q,u⟩ := asArm g (f.row.cutAt (x:=a-3) (by omega)) (by
    intro z h p; have := f.upper _ h p.1; have := p.2; unfold D at this; omega)
  have eq : flank a m (cut a c P (a-3))=flank a m P :=
    popEq (fun _ h l=>and_iff_left (by unfold D; omega))
  have lf : leftN m (cut a c P (a-3))=m-1 := by
    rw [show leftN m (cut a c P (a-3))=leftN m P from
      popEq (fun _ _ l=>before (by omega)),(f.live g).1]
  have y : shield d m (cut a c P (a-3)) := by
    refine ⟨?_,?_,(before (by omega)).mpr (f.live g).2.2.2⟩
    · intro j l b p; exact (f.live g).2.1 _ l b p.1
    have z : rightN d m (cut a c P (a-3))=rightN d m P :=
      popEq (fun _ _ k=>before (by omega))
    rw [z]; exact (f.live g).2.2.1
  exact ⟨t,(armLoss g q).mpr ⟨fun z=>by have := (bellIff.mp z).1; omega,
    by omega,.inr ⟨rfl,y⟩⟩⟩

end
end EvenG
