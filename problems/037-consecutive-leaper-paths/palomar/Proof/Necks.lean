module

public import Proof.Inner

@[expose] public section

namespace Thin.Fold
variable {r m a i k : Int} {D : Design r m a} {s : State} {P : Dot → Prop}

namespace Cap
variable (C : Cap r m)

/-- First interior level of the unfurled vertical portion. -/
def neck (i : Int) : Int := max 1 (min (i-C.l) (C.h-i))
theorem highNeck (i : Int) (hi : m≤2*r) : 1≤C.neck i ∧ 2*C.neck i≤C.h-C.l+1 := by
  have := C.edges
  unfold neck;omega

theorem onNeck (h : 1≤k) : C.neck i≤k ↔ ¬C.hole k i := by
  unfold neck hole;omega

theorem mirrored (i : Int) : C.neck (C.l+C.h-i)=C.neck i := by
  unfold neck;omega

end Cap

namespace Design
variable (D : Design r m a)
def core (P : Dot → Prop) (i : Int) := P (D.T.neck i,i)

theorem strip (i : Int) :
    1≤D.T.neck i ∧ 1≤D.B.neck i ∧ D.T.neck i + D.B.neck i≤r := by
  have := D.T.highNeck i D.upper
  have := D.B.highNeck i D.upper
  have := D.packed
  omega

theorem along (l : 1≤i) (h : i≤m-2) (d : D.T.neck i ≤ k) (e : k<r-D.B.neck i) :
    D.slot k i := by
  have := D.strip i
  exact (D.innerSlot (by omega) (by omega) l h).mpr
    ⟨(D.T.onNeck (by omega)).mp d,(D.B.onNeck (by omega)).mp (by omega)⟩

theorem inSide (h : i<m-r ∨ r≤i) : D.T.neck i=1 := by
  have := D.extra
  have := D.T.close
  unfold Cap.neck;omega

theorem bothSides (e : i=1 ∨ i=m-2) :
    D.T.neck i=1 ∧ D.B.neck i=1 := by
  have := D.T.edges
  have := D.B.edges
  unfold Cap.neck;omega

end Design
namespace Stable
variable (H : Stable D s P)
include H

theorem vertical (l : 1≤i) (h : i≤m-2) (d : D.T.neck i≤k) (e : k≤r-D.B.neck i) :
    P (k,i) ↔ D.core P i := by
  have := D.strip i
  exact (consecutive (fun j => P (j,i)) (D.T.neck i) k d
    (fun _ u v => H.spine (by omega) (by omega) l h (D.along l h u (by omega)))).symm

theorem horiz {j : Int} (b : band r m k j) :
    D.core P (j-1) ↔ D.core P j := by
  have a := (D.groups b).2
  have := D.sizes
  have := D.noHoles a.1
  have := D.noHoles a.2
  unfold band at b
  have e (i : Int) (l : 1≤i) (h : i≤m-2) (u : D.slot k i) : P (k,i) ↔ D.core P i := by
    have z := D.noHoles u
    apply H.vertical l h
    · exact (D.T.onNeck (by omega)).mpr z.1
    have := (D.B.onNeck (by omega)).mpr z.2
    omega
  exact (e _ (by omega) (by omega) a.1).symm.trans
    ((H.changeable (.inl b)).trans (e _ (by omega) (by omega) a.2))

theorem leftNames (l : 1≤i) (h : i<m-r) : D.core P i ↔ D.core P 1 := by
  apply Iff.symm
  refine consecutive (D.core P) _ _ l ?_
  intro j a b
  have e := H.horiz (k:=1+(j+1)%2) (j:=j+1) (.inl ⟨by omega,by omega,rfl⟩)
  rwa [show j+1-1=j by omega] at e

theorem rightNames (l : r≤i) (h : i≤m-2) : D.core P i ↔ D.core P (m-2) := by
  refine consecutive (D.core P) _ _ h ?_
  intro j a b
  have e := H.horiz (k:=1+(m-(j+1))%2) (j:=j+1) (.inr ⟨by omega,by omega,rfl⟩)
  rwa [show j+1-1=j by omega] at e

theorem sideNeck (l : 1≤i) (h : i≤m-2) (e : i=1 ∨ i=m-2)
    (b : 1≤k) (c : k≤r-1) : P (k,i) ↔ D.core P i := by
  have := D.bothSides e
  exact H.vertical l h (by omega) (by omega)

end Stable
end Thin.Fold
