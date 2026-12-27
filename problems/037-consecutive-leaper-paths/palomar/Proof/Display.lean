module

public import Proof.Represent
public import Proof.Coordinates
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace Thin.Fold

variable {r m a : Int} (h : Room r m a) {S : Type} {L : S → Wire}
include h

theorem Room.finite (spans : ∀ s, Span r m a (L s)) :
    Bounded (fun x => ∃ s, Node (Gnd r m a) (L s) x) := by
  let cell := Fin (3*r.toNat+1) × Fin (2*r+1+m).toNat
  let N := Fintype.card cell+1
  refine ⟨N,?_⟩
  intro f inside
  have hd (i : Fin N) :
      Fits a.toNat 0 (2*r+1+m).toNat r.toNat (name r a (f i)) ∧
      read r (name r a (f i)) = f i := by
    obtain ⟨s,g⟩ := inside i i.isLt
    exact h.recovery (spans s) g
  let xy := draw r.toNat a.toNat
  have col (i : Fin N) := draw_inside (hd i).1
  let coord (i : Fin N) : cell :=
    (⟨(xy (name r a (f i))).1,(col i).1⟩,⟨(xy (name r a (f i))).2,(col i).2⟩)
  apply Classical.byContradiction
  intro bad
  have inj : Function.Injective coord := by
    intro i j eq
    have e : xy (name r a (f i))=xy (name r a (f j)) :=
      Prod.ext (congrArg (fun u : cell => u.1.val) eq) (congrArg (fun u : cell => u.2.val) eq)
    have p := (draw_label (hd i).1).symm.trans ((congrArg (label r.toNat) e).trans (draw_label (hd j).1))
    have b := (hd i).2.symm.trans ((congrArg (read r) p).trans (hd j).2)
    apply Fin.ext
    exact Nat.le_antisymm (Nat.le_of_not_lt (fun l => bad ⟨j,i,l,i.isLt,b.symm⟩))
      (Nat.le_of_not_lt (fun l => bad ⟨i,j,l,j.isLt,b⟩))
  have u := Fintype.card_le_of_injective coord inj
  rw [Fintype.card_fin] at u
  exact Nat.not_succ_le_self _ u

/-- Preserve every selected incidence, including any prescribed cut and
    contacts, in a cyclic ordering of the actual folded sites. -/
theorem Room.ring [Nonempty S] (spans : ∀ s, Span r m a (L s))
    (deg : ∀ s p, Gnd r m a p → Tally (L s p) 2)
    (conn : Joined (Gnd r m a) L) :
    ∃ s, ∃ T : Trace Site, Strip r.toNat a.toNat 0 (2*r+1+m).toNat r.toNat T ∧
      ∀ ⦃p q⦄, L s p q → T.Edge (name r a (.inl p)) (name r a (.inr q)) := by
  have start : Gnd r m a (0,0) := by
    have := h.pos
    have := h.low
    simp only [Gnd]; omega
  obtain ⟨s,T,node,edge⟩ := assemble ⟨_,start⟩ (h.finite spans)
    (fun s => (spans s).assemble (deg s)) conn
  have info {x : Place} (t : T.Has x) := h.recovery (spans s) ((node x).mp t)
  have inj : ∀ ⦃x y⦄, T.Has x → T.Has y → name r a x = name r a y → x=y :=
    fun _ _ u v e => (info u).2.symm.trans ((congrArg (read r) e).trans (info v).2)
  refine ⟨s,T.map _ inj,⟨?_,?_,?_⟩,fun p q e => Trace.map_edge ((edge (.inl p) (.inr q)).mpr e)⟩
  · intro u t
    obtain ⟨x,hx,rfl⟩ := Trace.map_has.mp t
    exact (info hx).1
  · intro i x hi _ hx hp
    obtain ⟨p,g,e⟩ := h.lifts i x hi hx hp
    exact Trace.map_has.mpr ⟨.inl p,(node _).mpr g,e⟩
  rintro _ _ ⟨i,j,hi,hj,d,rfl,rfl⟩
  exact Room.step (spans s) ((edge (T.f i) (T.f j)).mp ⟨i,j,hi,hj,d,rfl,rfl⟩)

end Thin.Fold
