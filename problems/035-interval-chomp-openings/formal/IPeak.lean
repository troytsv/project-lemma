import IPlain
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def tc (a : Nat) (P : Board) := pop P (a+1) (2*a)

structure Peak (a c r d b : Nat) (P : Board) : Prop where
  row : Row a c d P
  kind : b=1 ∨ b=2
  top : P (2*a-b)
  cap : ∀ z, a<z → P z → a+r<z ∧ z≤2*a-b
  endPt : P (a-1) → b=1
  pair : P a

structure Link (a c r d b : Nat) (P : Board) extends Peak a c r d b P where
  odd : tc a P%2=1
  par : bot a P%2=1

theorem Peak.pin (g : Shape a c r d m) (f : Peak a c r d b P) : P 0 := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  exact f.row.2.2 _ f.pair 0 (.inl (by omega)) (by unfold D; omega)

theorem Peak.neighbor (g : Shape a c r d m) (f : Peak a c r d b P)
    (l : m+1-b≤x) (h : x<d) : P x := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have := f.kind
  exact f.row.2.2 _ f.top x (.inl h) (by unfold D; omega)

theorem Peak.fullEnd (g : Shape a c r d m) (f : Peak a c r d b P) :
    P (a-1) ↔ b=1 := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  exact ⟨f.endPt,fun h=>f.row.2.2 _ f.top _ (.inr (by omega)) (by unfold D; omega)⟩

theorem Peak.limit (g : Shape a c r d m) (f : Peak a c r d b P)
    (x) (p : P x) : x<2*a := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have := f.kind
  by_cases h : a<x
  · have := f.cap x h p; omega
  omega

theorem Peak.lower (g : Shape a c r d m) (f : Peak a c r d b P) (e : bot a P%2=0) :
    ∃ x, 0<x ∧ x<m+1-b ∧ P x := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have h := f.kind
  apply Classical.byContradiction; intro z
  have lone : pop P 0 (m+1-b)=1 :=
    popSingle (by omega) (by omega) (f.pin g) (fun x _ u p=>
      Nat.eq_zero_of_not_pos fun l=>z ⟨x,l,u,p⟩)
  have v := f.fullEnd g
  unfold bot at e
  rw [Gap.add _ (j:=m+1-b) (by omega) (by omega),
    Gap.add _ (j:=d) (l:=m+1-b) (by omega) (by omega),
    Gap.add _ (j:=a-1) (l:=d) (by omega) (by omega),lone,
    popfull (fun _ l u=>f.neighbor g l u),
    pop0 (l:=d) (r:=a-1) (by intro y l u p; have := f.row.1 _ p; unfold hole at this; omega)] at e
  have t := bitPop P (a-1); rw [show a-1+1=a by omega] at t
  rcases digit P (a-1) with ⟨_,_⟩|⟨_,_⟩ <;> simp only [v] at * <;> omega
end
end Isle
