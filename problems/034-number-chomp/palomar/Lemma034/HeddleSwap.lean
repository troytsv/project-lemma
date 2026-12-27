module

public import Lemma034.HeddleCycle

@[expose] public section

namespace Chomp.Loom.Heddle
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {D : Grid Z} {J i j k t x y : Nat} {u : Cell → Nat} {f : Nat → Nat}
variable {c d : Cell} {r : Chomp.Loom.Row}

/- A noncentral added row always reads a singleton column, and its twin
   reads that same column. -/
def leaf : Cell → Nat → Prop
  | .raw _, _ => False
  | .comp _ j, t | .dot j, t => j=t

def extra (c : Cell) := ∃ t, 9≤t ∧ leaf c t

theorem leaf_info (a : D.good c) (b : leaf c t) :
    t<D.length ∧ ∀ j, D.entry c j ↔ j=t := by
  cases c with
  | raw => exact False.elim b
  | comp r i =>
    change i=t at b
    subst t
    exact ⟨a.2.1,fun _ => Iff.rfl⟩
  | dot i =>
    change i=t at b
    subst t
    exact ⟨a.1,fun _ => Iff.rfl⟩

theorem has_twin (a : D.good c) :
    D.good (twin D c) ∧ twin D c ≠ c ∧ twin D (twin D c)=c := by
  cases c with
  | raw r =>
    obtain ⟨g,n,e⟩ := raw_cycle (D:=D) (r:=r) a
    rw [twin,twin,e]
    exact ⟨g,fun h => n (Cell.raw.inj h),rfl⟩
  | comp r t =>
    obtain ⟨v,l,b⟩ := a
    cases r with
    | act i =>
      obtain ⟨w,z⟩ := b
      have own : owns D t i := ⟨v,z⟩
      by_cases h : D.lone (t-10)
      · rw [twin,mate,ite_eq_left h,twin,ite_eq_right (show ¬t<9 by omega),
          ite_eq_right (show t≠9 by omega),unique_pick own h]
        exact ⟨⟨l,Or.inr (.inr ⟨w,h⟩)⟩,by nofun,rfl⟩
      obtain ⟨j,y,ne⟩ := has_second own h
      rw [twin,mate,ite_eq_right h,choose_other l own y ne,
        twin,mate,ite_eq_right h,choose_other l y own ne.symm]
      exact ⟨⟨y.1,l,w,y.2⟩,fun e => ne (Row.act.inj (Cell.comp.inj e).1),rfl⟩
    | pad =>
      change t=9 at b
      subst t
      exact ⟨⟨l,Or.inr (.inl ⟨rfl,v⟩)⟩,by nofun,rfl⟩
    | port j c => cases c <;> exact ⟨⟨v,l,b⟩,by nofun,rfl⟩
    | strip v' s c => cases c <;> exact ⟨⟨v,l,b⟩,by nofun,rfl⟩
  | dot t =>
    obtain ⟨l,h⟩ := a
    rcases h with h|⟨rfl,v⟩|⟨w,e⟩
    · obtain ⟨g,n,r⟩ := ink_cycle h
      rw [twin,ite_eq_left (small (ink_ok _ h)),twin,ite_eq_left (small (ink_ok _ g)),r]
      exact ⟨inkDot g,fun z => n (Cell.dot.inj z),rfl⟩
    · exact ⟨⟨v,l,rfl⟩,by nofun,rfl⟩
    obtain ⟨i,v,b,z⟩ := e
    have y := picked (R:=owns D t) ⟨i,v,b⟩
    have e : D.lone (t-10) := ⟨i,v,b,z⟩
    rw [twin,ite_eq_right (show ¬t<9 by omega),ite_eq_right (show t≠9 by omega),
      twin,mate,ite_eq_left e]
    exact ⟨⟨y.1,l,w,y.2⟩,by nofun,rfl⟩

theorem twin_leaf (a : leaf c t) : leaf (twin D c) t ∨
    (∃ i, i<9 ∧ c=.dot i) := by
  cases c with
  | raw => exact False.elim a
  | comp r j =>
    change j=t at a
    subst t
    left
    cases r with
    | act i => rw [twin,mate]; split <;> exact rfl
    | pad | port | strip => exact rfl
  | dot i =>
    change i=t at a
    subst t
    by_cases k : i<9
    · exact .inr ⟨i,k,rfl⟩
    left
    rw [twin,ite_eq_right k]
    split <;> exact rfl

theorem nonink_leaf (a : D.good c) (b : leaf c t) (n : ∀ i∈ink, c≠.dot i) :
    leaf (twin D c) t := by
  rcases twin_leaf (D:=D) b with q|⟨i,l,rfl⟩
  · exact q
  rcases a.2 with h|h|h
  · exact False.elim (n _ h rfl)
  · have := h.1; omega
  have := h.1; omega

theorem twin_extra (a : D.good c) (e : extra c) :
    extra (twin D c) ∧ ∀ i, D.entry c i ↔ D.entry (twin D c) i := by
  obtain ⟨t,k,l⟩ := e
  have n : ∀ i∈ink, c≠.dot i := by
    rintro i h rfl
    change i=t at l
    have := small (ink_ok i h)
    omega
  have l' := nonink_leaf a l n
  exact ⟨⟨t,k,l'⟩,fun i => ((leaf_info a l).2 i).trans
    ((leaf_info (has_twin a).1 l').2 i).symm⟩

theorem twin_tags (a : D.good c) (b : ∀ i∈ink, c≠.dot i) (k : i∈tags) :
    D.entry c i ↔ D.entry (twin D c) i := by
  have go (t : Nat) (l : leaf c t) : D.entry c i ↔ D.entry (twin D c) i :=
    ((leaf_info a l).2 i).trans
      ((leaf_info (has_twin a).1 (nonink_leaf a l b)).2 i).symm
  cases c with
  | raw r => exact raw_tags _ k
  | comp r t | dot t => exact go t rfl

theorem twin_avoid (a : D.good c) (b : ∀ i∈ink, c≠.dot i) :
    ∀ i∈ink, twin D c ≠ .dot i := by
  intro i k e
  have p := (has_twin a).2.2
  rw [e,twin,ite_eq_left (small (ink_ok _ k))] at p
  exact b _ (ink_cycle k).1 p.symm

end Chomp.Loom.Heddle
