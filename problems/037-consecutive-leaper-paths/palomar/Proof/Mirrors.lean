module

public import Proof.Necks

@[expose] public section

namespace Thin.Fold
variable {r m a i j k : Int} {D : Design r m a} {s : State} {P : Dot → Prop}

def Row (C : Cap r m) (d : Int) (Q : Int → Prop) :=
  ∀ j, C.turn d j → (Q (j-1) ↔ Q j)

namespace Row
variable {Q : Int → Prop} {C : Cap r m} (H : Row C k Q)
include H

theorem line (d : 0≤k) (l : C.l+k≤i) (h : i≤C.h-k) : Q i ↔ Q (C.l+k) := by
  have := C.edges
  refine (consecutive Q _ _ l ?_).symm
  intro z g t
  have e := H (z+1) (by unfold Cap.turn; omega)
  rwa [show z+1-1=z by omega] at e

theorem reflect (e : C.neck i=k) (b : 1≤k) (l : C.l<i) (h : i<C.h) :
    Q i ↔ Q (C.l+C.h-i) := by
  have := C.edges
  unfold Cap.neck at e
  exact (H.line (by omega) (by omega) (by omega)).trans
    (H.line (by omega) (by omega) (by omega)).symm

end Row

namespace Stable
variable (H : Stable D s P)
include H

theorem topRow (k : Int) : Row D.T k (fun x => P (k,x)) := by
  intro j h
  have b := D.T.order (s:=false) (k:=k) h
  exact H.pins.last.first.first b.1 b.2

theorem bottomRow (k : Int) : Row D.B k (fun x => P (r-k,x)) := by
  intro j h
  have b := D.B.order (s:=true) (k:=r-k) (j:=j) (by rw [show face r true (r-k)=k by simp [face];omega]; exact h)
  exact H.pins.last.first.last b.1 b.2

theorem upperIn (e : D.T.cross j) :
    (P (0,j-1) ↔ P (1,j)) ∧ (P (0,j) ↔ P (1,j-1)) := by
  have t : D.onAt s 0 j := .inl (.inl ⟨rfl,e⟩)
  exact ⟨H.first t,H.other t⟩

theorem lowerIn (e : D.B.cross j) :
    (P (r,j-1) ↔ P (r-1,j)) ∧ (P (r,j) ↔ P (r-1,j-1)) := by
  have t : D.onAt s (r-1) j := .inl (.inr (.inl ⟨rfl,e⟩))
  have a := H.first t
  have b := H.other t
  rw [show r-1+1=r by omega] at a b
  exact ⟨b.symm,a.symm⟩

theorem upperMirror (l : D.T.l<i) (h : i<D.T.h) :
    D.core P i ↔ D.core P (D.T.l+D.T.h-i) := by
  have := D.strip i
  unfold Design.core
  rw [D.T.mirrored]
  exact (H.topRow _).reflect rfl (by omega) l h

theorem lowerMirror (l : D.B.l<i) (h : i<D.B.h) :
    D.core P i ↔ D.core P (D.B.l+D.B.h-i) := by
  have b (z : Int) (a : D.B.l<z) (c : z<D.B.h) : P (r-D.B.neck z,z) ↔ D.core P z := by
    have := D.B.edges
    have := D.strip z
    exact H.vertical (by omega) (by omega) (by omega) (by omega)
  have f := b _ l h
  have g := b (D.B.l+D.B.h-i) (by omega) (by omega)
  rw [D.B.mirrored] at g
  have := D.strip i
  exact f.symm.trans (((H.bottomRow _).reflect rfl (by omega) l h).trans g)

theorem special (e : D.T.h=m-2) : P (1,m-1) ↔ D.core P (m-2) := by
  obtain ⟨lo,even⟩ := D.far e
  have := D.sizes
  have := D.rp
  have := D.topR
  have := D.tight lo
  have odd : D.R.p=1 := by omega
  have up : D.R.u=1 := by omega
  have end' := D.R.data.clear up
  rw [odd] at end'
  have t := D.R.data.value 0 (by omega) (by omega)
  have := D.R.tick 0 (by omega) (by omega)
  rw [show (0:Int)+1=1 by decide,D.R.start] at this
  have tick : D.R.bar 1=1 := by unfold Door.bar bit;split <;> omega
  have step : D.R.bar 2=1 := by unfold Door.bar bit;split <;> omega
  exact (H.firstR tick).trans (((H.edgeR (by omega) (by omega) step).1).trans
    (H.sideNeck (by omega) (by omega) (.inr rfl) (by omega) (by omega)))

theorem crossTop : D.core P 1 ↔ D.core P (m-2) := by
  have := D.sizes
  have := D.reach
  have := D.T.edges
  have x := (H.upperIn (j:=D.T.l) (by unfold Cap.cross;omega)).2
  have y := (H.upperIn (j:=D.T.h+1) (by unfold Cap.cross;omega)).1
  rw [show D.T.h+1-1=D.T.h by omega] at y
  have g := (H.topRow 0).line (i:=D.T.h) (by omega) (by omega) (by omega)
  rw [Int.add_zero] at g
  have c : P (1,D.T.l-1) ↔ D.core P 1 := by
    have l := H.leftNames (i:=D.T.l-1) (by omega) (by omega)
    change (P (D.T.neck (D.T.l-1),_) ↔ _) at l
    rwa [D.inSide (by omega)] at l
  have d : P (1,D.T.h+1) ↔ D.core P (m-2) := by
    by_cases a : D.T.h=m-2
    · rw [show D.T.h+1=m-1 by omega];exact H.special a
    have l := H.rightNames (i:=D.T.h+1) (by omega) (by omega)
    change (P (D.T.neck (D.T.h+1),_) ↔ _) at l
    rwa [D.inSide (by omega)] at l
  exact c.symm.trans (x.symm.trans (g.symm.trans (y.trans d)))

end Stable
end Thin.Fold
