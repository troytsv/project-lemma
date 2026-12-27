import BothB
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

/-- Remaining board at C_d. The edge case keeps a second fixed interval. -/
def coast (a d m : Nat) : Board := fun i =>
  i<m-2 ∨ 2*m-2≤i ∧ (d≠2*m ∨ i<2*m+2 ∨ a-1≤i)

abbrev Seal (a c d m : Nat) := Frozen a c (inner a d) (2*a+d) (coast a d m)

theorem Seal.low (_g : FieldG a c r d m s) (f : Seal a c d m P) :
    Stock a c d m P :=
  ⟨⟨f.1.1,fun _ l=>f.1.2.1 _ (by omega),f.1.2.2⟩,
    fun _ h=>f.1.2.1 _ (by omega) (.inr (by omega)),
    fun _ h _=>f.1.2.1 _ (by omega) (.inr (by omega))⟩

theorem Seal.base (g : F a c r d m s) (f : Seal a c d m P) : C a P 0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact f.1.2.1 _ (by omega) (.inr (by omega))

theorem Seal.mid (g : F a c r d m s) (f : Seal a c d m P) : heldX a r P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  intro j l h
  refine f.2 _ (.inr (by omega)) ?_
  rintro ⟨i,t,e⟩; unfold coast at t; omega

theorem Seal.earlyW (g : F a c r d m s) (f : Seal a c d m P) (h : d=2*m)
    (j : Nat) (l : 2≤j) (u : j<d-1) : E3 a P j := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine f.2 _ (.inr (by omega)) ?_
  rintro ⟨i,t,e⟩; unfold coast at t; omega

theorem Seal.quiet (g : F a c r d m s) (f : Seal a c d m P) : ¬baseWin a c d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rintro ⟨x,h,w⟩
  have e := (((f.low g).check g h).mp w).2
  unfold cs at e; rw [popfull (f.mid g)] at e; omega

theorem Seal.midHit (g : F a c r d m s) (f : Seal a c d m P)
    (l : r-2≤j) (h : j<a-2) :
    baseWin a c d m (cut a c P (2*a+j)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have w := f.low g
  have t : Stock a c d m (cut a c P (2*a+j)) :=
    ⟨w.front.cutAt (by omega),fun i h=>(skipC (by omega) h).mpr (w.full i h),
      fun i u z=>(before (by omega)).mpr (w.stock i u z)⟩
  refine ⟨a-2,by omega,(t.check g (by omega)).mpr ⟨rfl,?_⟩⟩
  have e : cs a (cut a c P (2*a+j)) (r-2) (a-2)+1=cs a P (r-2) (a-2) := by
    apply popDrop l h (f.mid g _ l h)
    intro z _ v; exact and_congr_right fun _=>by unfold D; omega
  unfold cs at *; rw [popfull (P:=C a P) (f.mid g)] at e; omega
end
end EvenG
