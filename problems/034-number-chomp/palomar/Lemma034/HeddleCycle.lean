module

public import Lemma034.Loom

@[expose] public section

namespace Chomp.Loom.Heddle
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {D : Grid Z} {J i j k t x y : Nat} {u : Cell → Nat} {f : Nat → Nat}
variable {c d : Cell} {r : Chomp.Loom.Row}

theorem small (a : i∈tags) : i<9 := (show ∀ i∈tags, i<9 by decide) i a

theorem loc (a : i∈tags) : i<D.length := by
  have := small a
  unfold Grid.length
  omega

theorem inkDot (a : i∈ink) : D.good (.dot i) :=
  ⟨loc (ink_ok _ a),Or.inl a⟩

/- Pair neighboring variable indices. When there is a last unpaired index,
   its partner is the padding row, present exactly then. -/
def rawSwap (n : Nat) : Chomp.Loom.Row → Chomp.Loom.Row
  | .act i => if i%2=1 then .act (i-1) else if i=n then .pad else .act (i+1)
  | .pad => .act n
  | .port j b => .port j (!b)
  | .strip v s l => .strip v s (!l)

theorem raw_cycle (a : D.valid r) :
    D.valid (rawSwap Z.n r) ∧ rawSwap Z.n r ≠ r ∧ rawSwap Z.n (rawSwap Z.n r) = r := by
  cases r with
  | act i =>
    change i≤Z.n at a
    by_cases o : i%2=1
    · have e : (i-1)%2≠1 := by omega
      have b : i-1≠Z.n := by omega
      rw [rawSwap,ite_eq_left o,rawSwap,ite_eq_right e,ite_eq_right b]
      exact ⟨show i-1≤Z.n by omega,fun h => (show i-1≠i by omega) (Row.act.inj h),
        congrArg Row.act (by omega)⟩
    by_cases b : i=Z.n
    · rw [rawSwap,ite_eq_right o,ite_eq_left b,rawSwap]
      exact ⟨show Z.n%2=0 by omega,by nofun,congrArg Row.act b.symm⟩
    rw [rawSwap,ite_eq_right o,ite_eq_right b,rawSwap,ite_eq_left (show (i+1)%2=1 by omega)]
    exact ⟨show i+1≤Z.n by omega,fun h => (show i+1≠i by omega) (Row.act.inj h),rfl⟩
  | pad =>
    change Z.n%2=0 at a
    rw [rawSwap,rawSwap,ite_eq_right (show Z.n%2≠1 by omega),ite_eq_left rfl]
    exact ⟨Nat.le_refl _,by nofun,rfl⟩
  | port j b => cases b <;> exact ⟨a,by nofun,rfl⟩
  | strip v s l => cases l <;> exact ⟨a,by nofun,rfl⟩

theorem raw_tags (r : Chomp.Loom.Row) (a : i∈tags) :
    D.bit r i ↔ D.bit (rawSwap Z.n r) i := by
  have := small a
  cases r with
  | act j =>
    rw [rawSwap]
    split
    · simp only [Grid.bit]; omega
    split <;> simp only [Grid.bit] <;> omega
  | pad => simp only [rawSwap,Grid.bit]; omega
  | port j b => exact Iff.rfl
  | strip v s l => exact Iff.rfl

/- Four marked singletons pair off independently. -/
def turnInk (t : Nat) := if t=3 then 6 else if t=6 then 3 else 15-t

theorem ink_cycle (a : i∈ink) :
    turnInk i∈ink ∧ turnInk i ≠ i ∧ turnInk (turnInk i)=i :=
  (show ∀ i∈ink, turnInk i∈ink ∧ turnInk i ≠ i ∧ turnInk (turnInk i)=i by decide) i a

def owns (D : Grid Z) (t i : Nat) : Prop := i≤Z.n ∧ D.on i (t-10)

noncomputable def pick (R : Nat → Prop) : Nat := by
  classical
  exact if e : ∃ j, R j then Classical.choose e else 0

theorem picked {R : Nat → Prop} (e : ∃ j, R j) : R (pick R) := by
  classical
  unfold pick
  rw [dite_eq_left e]
  exact Classical.choose_spec e

noncomputable def other (D : Grid Z) (t i : Nat) :=
  pick fun j => owns D t j ∧ j≠i

theorem choose_other (b : t<D.length) (a : owns D t i) (g : owns D t j) (ne : j≠i) :
    other D t i=j := by
  have h : owns D t (other D t i) ∧ other D t i ≠ i :=
    picked (R:=fun k => owns D t k ∧ k≠i) ⟨j,g,ne⟩
  apply Classical.byContradiction
  intro w
  have lt : t-10<D.count := by
    have := D.odd
    unfold Grid.length at b
    omega
  exact D.few i j _ a.1 g.1 h.1.1 ne.symm h.2.symm (Ne.symm w) _ lt a.2 g.2 h.1.2

theorem unique_pick (a : owns D t i) (h : D.lone (t-10)) : pick (owns D t)=i := by
  obtain ⟨j,_,_,g⟩ := h
  have e := picked (R:=owns D t) ⟨i,a⟩
  exact (g _ e.1 e.2).trans (g _ a.1 a.2).symm

theorem has_second (a : owns D t i) (h : ¬D.lone (t-10)) :
    ∃ j, owns D t j ∧ j≠i := by
  apply Classical.byContradiction
  intro u
  exact h ⟨i,a.1,a.2,fun j b c => Classical.byContradiction fun n => u ⟨j,⟨b,c⟩,n⟩⟩

noncomputable def mate (D : Grid Z) (i t : Nat) : Cell := by
  classical
  exact if D.lone (t-10) then .dot t else .comp (.act (other D t i)) t

noncomputable def twin (D : Grid Z) : Cell → Cell
  | .raw r => .raw (rawSwap Z.n r)
  | .comp (.act i) t => mate D i t
  | .comp .pad t => .dot t
  | .comp (.port j b) t => .comp (.port j (!b)) t
  | .comp (.strip v s l) t => .comp (.strip v s (!l)) t
  | .dot t => if t<9 then .dot (turnInk t)
              else if t=9 then .comp .pad t else .comp (.act (pick (owns D t))) t

end Chomp.Loom.Heddle
