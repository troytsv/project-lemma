import HBankLoss
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

def inner (a d : Nat) := hole (d+2) (a-3)
def bell (d m : Nat) (P : Board) :=
  pop P 0 (m-1)%2=1 ∧ (∀ j, m-1≤j → j<d-m → ¬P j) ∧
  pop P (d-m) (d+1)%2=0 ∧ P (d+1)

abbrev FullZ (a c d m : Nat) := Frozen a c (line a d m) (a+m+1) (inner a d)
abbrev shiftZ (a d m : Nat) (P : Board) := slide (a+m+1) (inner a d) P

theorem FullZ.head (_g : FieldG a c r d m s) (f : FullZ a c d m P) :
    Crown a c d m P :=
  ⟨⟨f.1.1,by intro; omega,f.1.2.2⟩,
    fun j h=>f.1.2.1 _ (by omega) (.inl h),
    f.1.2.1 _ (by omega) (.inr (.inr (by omega))),
    fun _ _ u=>f.1.2.1 _ (by omega) (.inr (.inr (by omega)))⟩

theorem FullZ.pivot (f : FullZ a c d m P) : P a :=
  f.1.2.1 a (by omega) (.inr (.inr (by omega)))

theorem FullZ.ringLive (g : FieldG a c r d m s) (f : FullZ a c d m P)
    (h : ring d m x) : P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact f.1.2.1 x (by have := h.2; omega) (.inr (.inl h))

theorem FullZ.long (g : FieldG a c r d m s) (f : FullZ a c d m P)
    (l : 2*a-m+3≤x) (h : x<2*a+m-2) : P x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine f.2 _ (.inr (.inr (by omega))) ?_
  rintro ⟨j,t,e⟩; unfold inner hole at t; omega

theorem FullZ.after (g : FieldG a c r d m s) (f : FullZ a c d m P) :
    Shore a c d m (cut a c P a) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨(crownMove g (f.head g) (by omega)).mpr (by omega),
    fun v=>v.2 (.inl rfl),?_,?_⟩
  · intro x h; exact (before (by have := h.2; omega)).mpr (f.ringLive g h)
  intro x p; have := p.2; unfold D at this; omega

theorem FullZ.rest (g : FieldG a c r d m s) (f : FullZ a c d m P)
    (x) (l : 2*a-m+3≤x) (u : x<2*a) : cut a c P a x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact ⟨f.long g l (by omega),by unfold D; omega⟩

theorem earlyBit (g : FieldG a c r d m s) (u : j<d+2) :
    shiftZ a d m P j ↔ cut a c P a (a+m+1+j) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold shiftZ slide
  rw [and_iff_right (show inner a d j from .inl u),cut,and_iff_left (by unfold D; omega)]

theorem earlyCount (g : FieldG a c r d m s) (u : t≤d+2) :
    pop (shiftZ a d m P) l t=pop (cut a c P a) (a+m+1+l) (a+m+1+t) := by
  rw [offsetPop]
  exact popEq (fun j _ h=>earlyBit g (by omega))

end
end EvenH
