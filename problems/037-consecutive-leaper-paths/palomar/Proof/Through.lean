module

public import Proof.Fabric

@[expose] public section

namespace Thin.Wide.Fabric
open Site

def read (P : Site → Prop) (l : Int) (i : Nat) (x : Int) := P (mark i (x+l).toNat)
def see (P : Site → Prop) (a : Nat) (l : Int) (k : Nat) (x : Int) :=
  P (tileMark a l k x)
def strand (P : Site → Prop) (a : Nat) (l : Int) (i : Nat) (j : Int) :=
  read P l i (2*j+lineParity a l i)

variable {r n a k i : Nat} {l t x : Int} {P : Site → Prop}
variable {F : Fabric r n a l t}

theorem view (P : Site → Prop) (b : k≤i) (c : i≤k+1)
    (e : x%2=lineParity a l i) : see P a l k x ↔ read P l i x := by
  unfold see read
  rw [place b c e]

theorem along (stable : ∀ ⦃u v⦄, F.edge u v → (P u ↔ P v)) (b : k<r) :
    Along (F.R k) (see P a l k) := by
  intro x y z h
  exact (stable (F.pin_edge b (pin.first h))).trans (stable (F.pin_edge b (pin.last h))).symm

theorem at_bank (P : Site → Prop) (b : k≤i) (c : i≤k+1)
    {p : Int} (e : lineParity a l i=p) (j : Int) :
    bank (see P a l k) p j ↔ strand P a l i j := by
  subst p
  exact view P b c (by unfold lineParity; omega)

theorem paired_swap (hr : 3≤r) (P : Site → Prop) (b : k≤i) (c : i≤k+1)
    {p : Int} (e : lineParity a l i=p) :
    Paired r (bank (see P a l k) p) ↔ Paired r (strand P a l i) :=
  ⟨fun h => h.congr (by omega) (fun j _ _ => at_bank P b c e j),
   fun h => h.congr (by omega) (fun j _ _ => (at_bank P b c e j).symm)⟩

variable (F) (stable : ∀ ⦃u v⦄, F.edge u v → (P u ↔ P v))
include stable

theorem through (lo : 2≤k) (hi : k+1<r) (j : Int) (bj : 0≤j) (hj : j<2*(r:Int)+2) :
    strand P a l k j ↔ strand P a l (k+1) j := by
  have H := (F.middle k lo hi).straight _ (along stable (by omega)) j bj hj
  have H : bank (see P a l k) 0 j ↔ bank (see P a l k) 1 j := by
    simpa only [bank,Int.add_zero] using H
  by_cases e : lineParity a l k=0
  · exact (at_bank P (Nat.le_refl k) (by omega) e j).symm.trans
      (H.trans (at_bank P (i:=k+1) (by omega) (by omega) (by unfold lineParity at *; omega) j))
  exact (at_bank P (Nat.le_refl k) (by omega) (p:=1)
    (by unfold lineParity at *; omega) j).symm.trans
    (H.symm.trans (at_bank P (i:=k+1) (by omega) (by omega) (by unfold lineParity at *; omega) j))

theorem to_second (lo : 2≤i) (hi : i<r) (j : Int) (bj : 0≤j) (hj : j<2*(r:Int)+2) :
    strand P a l i j ↔ strand P a l 2 j := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases z : i+1=2
    · rw [z]
    exact (F.through stable (by omega) hi j bj hj).symm.trans (ih (by omega) (by omega))

theorem meet :
    Balanced r (see P a l 1) := by
  have hr := F.large
  have top := (paired_swap (a:=a) (l:=l) (i:=1) (k:=0) hr P (by omega) (by omega)
    (by unfold lineParity; omega : lineParity a l 1=1-lineParity a l 0)).mp
      (F.top.turns _ (along stable (by omega)))
  have endPair := (paired_swap (a:=a) (l:=l) (i:=r-1) (k:=r-1) hr P (by omega) (by omega)
    (by unfold lineParity; omega : lineParity a l (r-1)=1-lineParity a l r)).mp
      (F.bot.turns _ (along stable (by omega)))
  have snd := endPair.congr (by omega) (F.to_second stable (by omega) (by omega))
  by_cases e : lineParity a l 1=0
  · exact ⟨(paired_swap hr P (by omega) (by omega) e).mpr top,
      (paired_swap hr P (i:=2) (by omega) (by omega) (by unfold lineParity at *; omega)).mpr snd⟩
  exact ⟨(paired_swap hr P (i:=2) (by omega) (by omega) (by unfold lineParity at *; omega)).mpr snd,
    (paired_swap hr P (i:=1) (by omega) (by omega) (by unfold lineParity at *; omega)).mpr top⟩

end Thin.Wide.Fabric
