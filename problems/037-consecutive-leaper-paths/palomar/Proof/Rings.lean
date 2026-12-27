module

public import Proof.Mirrors

@[expose] public section

namespace Thin.Fold
variable {r m a i k : Int} {D : Design r m a} {s : State} {P : Dot → Prop}

/-- Two reflections with sums differing by two leave no stranded
    central strand. If the first image is still central, the second
    reflection lowers the index strictly. -/
theorem retreat (r m : Int) (P : Int → Prop) (h : r+3≤m)
    (sides : ∀ i, 1≤i → i≤m-2 → (i<m-r ∨ r≤i) → P i)
    (x y : Int) (eq : y+2=x)
    (f : ∀ i, m-r≤i → i<r → (P i ↔ P (x-i)))
    (g : ∀ i, m-r≤i → i<r → (P i ↔ P (y-i)))
    (bound : ∀ i, m-r≤i → i<r → 1≤x-i ∧ x-i≤m-2) :
    ∀ i, 1≤i → i≤m-2 → P i := by
  suffices ∀ n : Nat, ∀ i : Int, 1≤i → i≤m-2 → i<n → P i from
    fun i l b => this (i.toNat+1) i l b (by omega)
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro i l u t
    by_cases z : i<m-r ∨ r≤i
    · exact sides i l u z
    apply (f i (by omega) (by omega)).mpr
    have b := bound i (by omega) (by omega)
    by_cases w : x-i<m-r ∨ r≤x-i
    · exact sides _ b.1 b.2 w
    apply (g (x-i) (by omega) (by omega)).mpr
    exact ih _ (by omega) (by omega) (by omega)

theorem Row.full {Q : Int → Prop} {C : Cap r m} (H : Row C 0 Q) (hi : m≤2*r)
    (e : 2≤C.l ∨ C.h≤m-3)
    (left : ∀ j, 1≤j → j≤C.l → C.cross j → Q (j-1))
    (right : ∀ j, C.h<j → j<m → C.cross j → Q j)
    (centre : (2≤C.l → C.cross C.l → Q C.l) ∧ (C.h≤m-3 → C.cross (C.h+1) → Q C.h))
    (l : 0≤i) (u : i<m) : Q i := by
  have := C.edges
  by_cases a : i<C.l
  · by_cases p : (i+1)%2=C.l%2
    · have q := left (i+1) (by omega) (by omega) (by unfold Cap.cross;omega)
      rwa [show i+1-1=i by omega] at q
    have t := H (i+1) (by unfold Cap.turn; omega)
    rw [show i+1-1=i by omega] at t
    apply t.mpr
    have q := left (i+2) (by omega) (by omega) (by unfold Cap.cross;omega)
    rwa [show i+2-1=i+1 by omega] at q
  by_cases b : C.h<i
  · by_cases p : i%2=C.l%2
    · exact right i b u (by unfold Cap.cross;omega)
    exact (H i (by unfold Cap.turn;omega)).mp
      (right (i-1) (by omega) (by omega) (by unfold Cap.cross;omega))
  apply (H.line (by omega) (by omega) (by omega)).mpr
  rcases e with e|e
  · rw [Int.add_zero];exact centre.1 e (by unfold Cap.cross;omega)
  apply (H.line (i:=C.h) (by omega) (by omega) (by omega)).mp
  exact centre.2 e (by unfold Cap.cross;omega)

namespace Stable
variable (H : Stable D s P)
include H

theorem names (root : D.core P 1) : ∀ j, 1≤j → j≤m-2 → D.core P j := by
  have := D.sizes
  have := D.T.edges
  have := D.B.edges
  have sides (j : Int) (l : 1≤j) (u : j≤m-2) (z : j<m-r ∨ r≤j) : D.core P j := by
    rcases z with z|z
    · exact (H.leftNames l z).mpr root
    exact (H.rightNames z u).mpr (H.crossTop.mp root)
  have t (i : Int) (l : m-r≤i) (u : i<r) :
      D.core P i ↔ D.core P (D.T.l+D.T.h-i) := H.upperMirror (by omega) (by omega)
  have b (i : Int) (l : m-r≤i) (u : i<r) :
      D.core P i ↔ D.core P (D.B.l+D.B.h-i) := H.lowerMirror (by omega) (by omega)
  rcases D.delta with z|z
  · exact retreat r m _ D.lower sides _ _ z b t (by intros;omega)
  exact retreat r m _ D.lower sides _ _ z t b (by intros;omega)

theorem middle (root : D.core P 1) (l : 1≤i) (u : i≤m-2) (lo : 1≤k) (hi : k≤r-1) :
    P (k,i) := by
  have z := H.names root
  have a := D.T.edges
  have b := D.B.edges
  by_cases first : k<D.T.neck i
  · have t := first
    unfold Cap.neck at t
    have e : D.T.neck (D.T.l+k)=k := by unfold Cap.neck;omega
    have p := (H.topRow k).line (i:=i) (by omega) (by omega) (by omega)
    apply p.mpr
    have q := z (D.T.l+k) (by omega) (by omega)
    unfold Design.core at q
    rwa [e] at q
  by_cases last : r-k<D.B.neck i
  · have t := last
    unfold Cap.neck at t
    have e : D.B.neck (D.B.l+(r-k))=r-k := by unfold Cap.neck;omega
    have p := (H.bottomRow (r-k)).line (i:=i) (by omega) (by omega) (by omega)
    rw [show r-(r-k)=k by omega] at p
    apply p.mpr
    have := D.strip (D.B.l+(r-k))
    exact (H.vertical (by omega) (by omega) (by omega) (by omega)).mpr
      (z _ (by omega) (by omega))
  exact (H.vertical l u (by omega) (by omega)).mpr (z i l u)

end Stable
end Thin.Fold
