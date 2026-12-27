module

public import Lemma034.GardenBase

@[expose] public section

namespace Chomp.Garden
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V A B C D E F G H W L P Q : Pool} {m N x y p q i j k z t h a b : Nat}
theorem Stand.fixIt (v : Stand S U W C D E F N)
    (g : Numerical S m) (q : Pattern S W C D N)
    (a : num N E%2=0 ∨ num N F%2=0)
    (b : ¬(num N (low S U)%2=0 ∧ num N E%2=0 ∧ num N F%2=0)) :
    Rescue S U W C D N := by
  by_cases h : num N E%2=0
  · by_cases j : num N F%2=0
    · exact v.down g q h j (by omega)
    exact (v.swap.fixL g q.right q.wd q.cd.symm (by omega) h).swap
  exact v.fixL g q.left q.wc q.cd (by omega) (by omega)

theorem stay (e : ¬underTop S C p) (z : subset A C) : ¬underTop S A p :=
  fun ⟨i,t,q⟩ => e ⟨i,z i t,q⟩

theorem Stand.fault (v : Stand S U W C D E F N)
    (g : Numerical S m) (q : Pattern S W C D N)
    (a : num N E%2=0) (b : num N F%2=0)
    (c : num N (low S U)%2=0) (s : safe U x) (l : Losing S (remove S U x)) :
    Rescue S (remove S U x) W C D N := by
  by_cases u : Atom S x
  · have p : low S U x := ⟨u,s.1⟩
    by_cases w : underTop S W x
    · exact False.elim (v.step q g p w (.inl c) l)
    have := v.d.lost g p
    by_cases h : underTop S E x
    · have t := q.sides x u w ⟨h.choose,v.c _ h.choose_spec.1,h.choose_spec.2⟩
      exact (v.dry g x w (stay t v.f)).fixIt g q (.inr b) (by omega)
    exact (v.swap.dry g x w h).swap.fixIt g q (.inl a) (by omega)
  rcases (v.h x).mp ⟨s,u⟩ with w|t|t
  · exact False.elim (v.roof q g w l)
  · have := target_move g v.d v.r v.h.e t
    exact (v.upper g q.wc q.cd t).fixIt g q (.inr b) (by omega)
  have := target_move g v.d v.r v.h.f t
  exact (v.swap.upper g q.wd q.cd.symm t).swap.fixIt g q (.inl a) (by omega)

theorem passive (g : Numerical S m) (q : Pattern S W C D N)
    (z : BaseOK S U W C D N) : Losing S U := by
  generalize eq : num N U=k
  induction k using Nat.strongRecOn generalizing U with
  | ind k ih =>
    obtain ⟨E,F,v,c,a,b⟩ := z
    apply (v.d.play g).mpr
    rintro ⟨x,s,l⟩
    obtain ⟨p,r,u⟩ := v.fault g q a b c s l
    exact losing_excludes l p r (ih _ (Nat.lt_of_lt_of_eq
      (Nat.lt_trans ((v.d.cut g x).size g r) (v.d.size g s)) eq) u rfl)

theorem partly (v : Stand S U W C D E F N)
    (g : Numerical S m) (q : Pattern S W C D N) (a : num N E%2=0 ∨ num N F%2=0) :
    Losing S U ↔ num N (low S U)%2=0 ∧ num N E%2=0 ∧ num N F%2=0 := by
  constructor
  · intro l
    apply Classical.byContradiction
    intro b
    obtain ⟨x,r,u⟩ := v.fixIt g q a b
    exact losing_excludes l _ r (passive g q u)
  exact fun c => passive g q ⟨E,F,v,c⟩

end Chomp.Garden
