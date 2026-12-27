import GArmLoss
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

/-- A split after a short ordinary move. A low upper point is strictly
    before i. The high group starts at r+i. -/
structure Lane (a c r d m i : Nat) (P : Board) : Prop where
  row : GRow a c d P
  small : ∀ z, P z → z<2*a
  edge : i<m
  gap : ∀ j, j<a → T a P j → j<i ∨ r+i≤j

theorem Lane.smallStep (f : Lane a c r d m i P) (x) :
    Lane a c r d m i (cut a c P x) :=
  ⟨f.row.cutAt (by omega),fun _ v=>f.small _ v.1,f.edge,fun _ h p=>f.gap _ h p.1⟩

theorem upperEq (a) (P : Board) : nUpper a P=bs a P 0 a := by
  unfold bs T; rw [←offsetPop,Nat.add_zero,show a+a=2*a by omega]


theorem Lane.lowOnly (g : F a c r d m s) (f : Lane a c r d m i P)
    (h : ∀ j, r≤j → j<a → ¬T a P j) :
    Arm a c r d m true P ∧ nUpper a P=low a r P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.edge
  constructor
  · refine ⟨f.row,f.small,?_⟩
    intro z l p
    have := f.small z p
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    have t := f.gap j (by omega) p
    have e : j<r := Nat.lt_of_not_ge (fun u=>h j u (by omega) p)
    simp only [ite_true]; omega
  rw [upperEq,splitB g.toFrame,show high a r P=0 from pop0 h,Nat.add_zero]

theorem Lane.highOnly (g : F a c r d m s) (f : Lane a c r d m i P)
    (h : ∀ j, j<r → ¬T a P j) :
    Arm a c r d m false P ∧ nUpper a P=high a r P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  constructor
  · refine ⟨f.row,f.small,?_⟩
    intro z l p
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    have e : r≤j := Nat.le_of_not_gt (fun u=>h j u p)
    change a+r≤a+j; omega
  rw [upperEq,splitB g.toFrame,show low a r P=0 from pop0 (fun j _=>h j),Nat.zero_add]

end
end EvenG
