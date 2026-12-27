module

public import Proof.Responses

@[expose] public section

namespace Thin.Fold

theorem consecutive (P : Int → Prop) (b d : Int) (bd : b≤d)
    (step : ∀ k, b≤k → k<d → (P k ↔ P (k+1))) : P b ↔ P d := by
  suffices ∀ n : Nat, b+n≤d → (P b ↔ P (b+n)) by
    have t := this (d-b).toNat (by omega)
    rwa [show b+((d-b).toNat:Int)=d by omega] at t
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    rw [Int.natCast_succ,← Int.add_assoc]
    exact (ih (by omega)).trans (step _ (by omega) (by omega))

variable {r m a i k : Int} {D : Design r m a} {s : State} {P : Dot → Prop}
namespace Stable
variable (H : Stable D s P)
include H

theorem detourL (d : D.L.bend k=1) :
    (P (k,1) ↔ P (k+1,1)) ∧ (P (k,0) ↔ P (k,1)) ∧ (P (k+1,0) ↔ P (k,1)) := by
  have f : D.onAt s k 1 := .inl (.inr (.inr (.inl ⟨rfl,d⟩)))
  have t : P (k,0) ↔ P (k+1,0) :=
    D.left.backAndForth H.pins.last.last.first.first d
  have p := H.other f
  have q := H.first f
  exact ⟨p.trans (t.symm.trans q),t.trans p.symm,p.symm⟩

theorem detourR (d : D.R.bend k=1) :
    (P (k,m-2) ↔ P (k+1,m-2)) ∧ (P (k,m-1) ↔ P (k,m-2)) ∧
      (P (k+1,m-1) ↔ P (k,m-2)) := by
  have f : D.onAt s k (m-1) := .inl (.inr (.inr (.inr ⟨rfl,d⟩)))
  have t : P (k,m-1) ↔ P (k+1,m-1) :=
    D.right.backAndForth H.pins.last.last.first.last d
  have p := H.first f
  have q := H.other f
  rw [show m-1-1=m-2 by omega] at p q
  exact ⟨p.trans (t.symm.trans q),t.trans p.symm,p.symm⟩

theorem spine (a : 1≤k) (b : k≤r-2) (x : 1≤i) (y : i≤m-2) (g : D.slot k i) :
    P (k,i) ↔ P (k+1,i) := by
  by_cases f : D.fixedTurn k i
  · have l : i=1 ∧ D.L.bend k=1 := by unfold Design.fixedTurn at f;omega
    rw [l.1];exact (H.detourL l.2).1
  by_cases u : D.fixedTurn k (i+1)
  · have l : i=m-2 ∧ D.R.bend k=1 := by unfold Design.fixedTurn at u;omega
    rw [l.1];exact (H.detourR l.2).1
  exact H.rise g f u

theorem edgeL (l : 2≤k) (h : k≤r-2) (b : D.L.bar k=1) :
    (P (k,0) ↔ P (k,1)) ∧ (P (k+1,0) ↔ P (k,1)) := by
  have := D.large
  by_cases d : D.L.bend k=1
  · exact (H.detourL d).2
  have v := D.L.limits k
  have f : D.freeTurn k 1 := .inr ⟨l,h,.inl ⟨rfl,b,by omega⟩⟩
  have w : P (k,0) ↔ P (k,1) := H.changeable f
  have u := H.rise ((D.border (by omega) (by omega)).mpr b)
    (by unfold Design.fixedTurn;omega) (D.clear f)
  exact ⟨w,u.symm.trans w⟩

theorem edgeR (l : 2≤k) (h : k≤r-2) (b : D.R.bar k=1) :
    (P (k,m-1) ↔ P (k,m-2)) ∧ (P (k+1,m-1) ↔ P (k,m-2)) := by
  have := D.large
  by_cases d : D.R.bend k=1
  · exact (H.detourR d).2
  have v := D.R.limits k
  have f : D.freeTurn k (m-1) := .inr ⟨l,h,.inr ⟨rfl,b,by omega⟩⟩
  have w := (H.changeable f).symm
  rw [show m-1-1=m-2 by omega] at w
  have u := H.rise ((D.farBorder (by omega) (by omega)).mpr b)
    (D.clear f) (by unfold Design.fixedTurn;omega)
  exact ⟨w,u.symm.trans w⟩

theorem firstL (b : D.L.bar 1=1) : P (1,0) ↔ P (2,0) := by
  have := D.sizes
  have := D.L.noTurn
  exact H.rise ((D.border (by omega) (by omega)).mpr b)
    (by unfold Design.fixedTurn;omega) (by unfold Design.fixedTurn;omega)

theorem firstR (b : D.R.bar 1=1) : P (1,m-1) ↔ P (2,m-1) := by
  have := D.sizes
  have := D.R.noTurn
  exact H.rise ((D.farBorder (by omega) (by omega)).mpr b)
    (by unfold Design.fixedTurn;omega) (by unfold Design.fixedTurn;omega)

end Stable
end Thin.Fold
