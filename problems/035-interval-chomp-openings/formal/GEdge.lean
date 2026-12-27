import GOutside
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

structure Edge (a c d m : Nat) (P : Board) : Prop where
  small : d=2*m
  row : GRow a c d P
  botEq : bot a P%2=0
  on : ∀ i, i<a → inner a d i → i≠m-1 → P i
  hole : ¬P (m-1)
  upper : ∀ z, a≤z → P z → z<a+m-1 ∨ 2*a-1≤z ∧ z<2*a+m-1

theorem Edge.first (g : F a c r d m s) (f : Full a c d P) (l : d=2*m) :
    Edge a c d m (cut a c P (m-1)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨l,(EvenG.row f).cutAt (by omega),(anyHead g f (by omega)).2.1,?_,fun p=>p.2 (.inl rfl),?_⟩
  · intro i u w t; exact (hkeep (by omega) u).mpr ⟨f.2.1 i u w,t⟩
  intro z h p; have := p.2; unfold D at this; omega

theorem Edge.up (_g : F a c r d m s) (f : Edge a c d m P) (h : a≤x) :
    Edge a c d m (cut a c P x) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨f.small,f.row.cutAt (by omega),by rw [intact]; exact f.botEq,
    fun _ k w u=>(before (by omega)).mpr (f.on _ k w u),fun q=>f.hole q.1,
    fun _ k t=>f.upper _ k t.1⟩

theorem Edge.live (g : F a c r d m s) (f : Edge a c d m P) :
    leftN m P=m-1 ∧ shield d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have v := f.small
  refine ⟨?_,?_,?_,f.on _ (by omega) (.inl (by omega)) (by omega)⟩
  · unfold leftN
    rw [popfull (fun i _ h=>f.on i (by omega) (.inl (by omega)) (by omega)),Nat.sub_zero]
  · intro j l u; rw [show j=m-1 by omega]; exact f.hole
  unfold rightN
  rw [popfull (fun i l h=>f.on i (by omega) (.inl (by omega)) (by omega))]
  omega

theorem Edge.attack (g : F a c r d m s) (f : Edge a c d m P)
    (l : x<m-1) (p : P x) : bell d m (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  obtain ⟨t,z⟩ := f.live g
  rw [bellIff,noTail g l]
  have e : leftN m (cut a c P x)+1=leftN m P :=
    popDrop (Nat.zero_le _) l p (fun _ _ k=>hkeep (by omega) (by omega))
  exact ⟨by omega,z⟩

end
end EvenG
