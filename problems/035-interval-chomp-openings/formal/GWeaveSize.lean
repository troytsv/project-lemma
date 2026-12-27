import GWeave
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}
theorem gEndCount (g : F a c r d m s) (u : GRow a c d P) :
    bot a P = pop P 0 (d+2) + bit P (a-3)+bit P (a-2)+bit P (a-1) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven
  have e : pop P (d+2) (a-3)=0 := by
    apply pop0; intro z l h p
    have := u.1 _ p; unfold inner hole at this; omega
  have h : pop P (a-3) a=bit P (a-3)+bit P (a-2)+bit P (a-1) := by
    have eq : a-3+1+1+1=a := by omega
    conv => lhs; arg 3; rw [←eq]
    rw [pop,pop,pop,pop0 (by intro; omega),ite_eq_left (by omega),
      ite_eq_left (by omega),ite_eq_left (by omega)]
    rw [show a-3+1+1=a-1 by omega,show a-3+1=a-2 by omega,Nat.zero_add]
  unfold bot
  rw [Gap.add _ (j:=d+2) (by omega) (by omega),Gap.add _ (l:=d+2) (j:=a-3)
    (by omega) (by omega),e,h]
  omega


theorem Weave.ordinary (g : F a c r d m s) (b : Weave a c r d m t v w P) :
    pop P 0 (d+2)%2=1 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have z := b.botEq
  rw [gEndCount g b.row] at z
  rcases b.last with ⟨f,x,y,u⟩|⟨f,x,y,u⟩|⟨f,x,y,u⟩|⟨f,x,y⟩
  · rw [bit1 x,bit1 y,bit1 u] at z; omega
  · rw [bit1 x,bit0 y,bit0 u] at z; omega
  · rw [bit1 x,bit1 y,bit0 u] at z; omega
  by_cases h : P (a-2)
  · rw [bit0 x,bit1 h,bit1 (y.mp h)] at z; omega
  rw [bit0 x,bit0 h,bit0 (mt y.mpr h)] at z; omega

theorem Weave.isolated (g : F a c r d m s) (b : Weave a c r d m t v w P) :
    pop P t (v+1)%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have h := b.ordinary g
  rw [Gap.add _ (j:=t) (by omega) (by omega),
    Gap.add _ (l:=t) (j:=v+1) (by omega) (by omega),
    popfull (l:=0) (fun _ _ l=>b.fullL g l),
    popfull (l:=v+1) (fun _ l u=>b.fullR g (by omega) (by omega))] at h
  omega

theorem Weave.mark (g : F a c r d m s) (b : Weave a c r d m t v w P) (e : d=2*m) :
    bell d m (cut a c P (m-1)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have sz := b.size; unfold limits at sz
  have h := b.ordinary g
  rw [Gap.add _ (j:=m-1) (by omega) (by omega),
    popfull (l:=m-1) (fun _ l u=>b.fullR g (by omega) (by omega))] at h
  refine ⟨?_,?_,?_,?_⟩
  · rw [popEq (Q:=P) (fun _ _ l=>before l)]; omega
  · intro j l u p; exact p.2 (.inl (by omega))
  · rw [popfull (fun _ l u=>show cut a c P (m-1) _ from
      ⟨b.fullR g (by omega) (by omega),by unfold D; omega⟩)]; omega
  exact ⟨b.fullR g (by omega) (by omega),by unfold D; omega⟩

end
end EvenG
