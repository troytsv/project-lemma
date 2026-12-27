module

public import Proof.Order
public import Proof.Flow
public import Proof.Roles
public import Proof.Coordinates
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace Thin.Wide.Fabric
open Site
variable {r n a : Nat} {l t : Int} (F : Fabric r n a l t)

theorem small :
    ∃ N : Nat, ∀ f : Nat → Site, (∀ i, i < N → F.node (f i)) →
      ∃ i j, i < j ∧ j < N ∧ f i = f j := by
  let cell := Fin (3*r+1) × Fin n
  let N := Fintype.card cell+1
  refine ⟨N,?_⟩
  intro f inside
  have hd (i : Fin N) := F.fits (inside _ i.isLt)
  have col (i : Fin N) := draw_inside (hd i)
  let coord (i : Fin N) : cell :=
    (⟨(draw r a (f i)).1,(col i).1⟩,⟨(draw r a (f i)).2,(col i).2⟩)
  apply Classical.byContradiction
  intro h
  have inj : Function.Injective coord := by
    intro i j eq
    have e : draw r a (f i)=draw r a (f j) :=
      Prod.ext (congrArg (fun u : cell => u.1.val) eq) (congrArg (fun u : cell => u.2.val) eq)
    have p := (draw_label (hd i)).symm.trans ((congrArg (label r) e).trans (draw_label (hd j)))
    apply Fin.ext
    exact Nat.le_antisymm (Nat.le_of_not_lt (fun l => h ⟨j,i,l,i.isLt,p.symm⟩))
      (Nat.le_of_not_lt (fun l => h ⟨i,j,l,j.isLt,p⟩))
  have u := Fintype.card_le_of_injective coord inj
  rw [Fintype.card_fin] at u
  exact Nat.not_succ_le_self _ u

theorem ring :
    ∃ A : Trace Site, Strip r a 0 n r A ∧ (∀ x y, A.Edge x y ↔ F.edge x y) := by
  have hr := F.large
  have access := F.join.contact
  have start := F.pin_edge (by omega) access
  have conn (P : Site → Prop) (stable : ∀ ⦃u v⦄, F.edge u v → (P u ↔ P v)) :
      ∀ ⦃u v⦄, F.node u → F.node v → (P u ↔ P v) := fun _ _ hu hv =>
    (F.unified stable hu).trans (F.unified stable hv).symm
  obtain ⟨A,_,mem,step⟩ := ordered_ring F.node F.edge ⟨_,F.left start⟩ F.small (fun _ _ h => F.symmetric h) (fun _ _ h => F.left h)
    (by intro x; cases x <;> exact id) (fun _ h => F.degree h) conn
  exact ⟨A,⟨fun _ h => F.fits ((mem _).mp h),fun _ _ b _ c e => (mem _).mpr ⟨b,c,e⟩,
    fun _ _ h => F.legal ((step _ _).mp h)⟩,step⟩

theorem lit {x : Nat} {k i : Nat} (b : k<r) (e : k≤i) (g : i≤k+1)
    (h : Cap r l t (lineParity a l i) (F.R k))
    (lo : l≤x) (hi : (x:Int)<2*r+2+l) (colour : (i+x)%2=a) :
    F.edge (mark i x) (aux k (x+r+1)) ∧ F.edge (mark i (x+(2*r+2))) (aux k (x+r+1)) := by
  have L := h.bars ((x:Int)-l) (by omega) (by omega) (by unfold lineParity; omega)
  refine ⟨⟨b,e,g,colour,?_⟩,⟨b,e,g,by omega,?_⟩⟩
  · rw [show ((x+r+1 : Nat):Int)-l=x-l+r+1 by omega]
    exact L.1
  rw [show ((x+r+1 : Nat):Int)-l=x-l+r+1 by omega,
      show ((x+(2*r+2):Nat):Int)-l=x-l+2*r+2 by omega]
  exact L.2

end Thin.Wide.Fabric
