module

public import Proof.Harbor
public import Proof.HalfTurn

@[expose] public section

namespace Thin.Fold
open Site

/-- Three extra columns. A half turn interchanges the colours, reverses
the order of the two marks and turns an east contact into a west one. -/
theorem just (r m : Int) (h : 6≤r) (e : m=r+3) :
    EndBand r.toNat (2*r+1+m).toNat 0 0 (2*r.toNat+2) ∧
    EndBand r.toNat (2*r+1+m).toNat 1 (r.toNat+1) (2*r.toNat+2) := by
  obtain ⟨D⟩ := design h (m:=m) (a:=0) (by omega) (by omega) (by decide) (by decide) (fun _ => rfl)
  obtain ⟨s,A,H⟩ := D.realize
  have p := D.third s e
  have q := H.link p (by decide) (by omega)
  have u := H.band p (by decide) (by omega) (by simp) (by decide)
  rw [show (2*r+2).toNat=2*r.toNat+2 by omega] at q u
  refine ⟨u,?_⟩
  obtain ⟨i,w⟩ := H.east
  obtain ⟨B,G,t⟩ := mirrored H.spans (by decide) (b:=1) (by omega)
  have W := t w
  have P := t q.2.1
  have Q := t q.1
  simp only [mirror,Int.toNat_zero,Nat.sub_zero,Nat.zero_add] at W P Q
  rw [show (2*r+1+m).toNat-1-(2*r+m).toNat=0 by omega,
      show (2*r+1+m).toNat-1-(r+m).toNat=r.toNat by omega] at W
  rw [show (2*r+1+m).toNat-1-(2*r.toNat+2)=r.toNat+1 by omega] at P
  refine ⟨B,_,_,r.toNat-1,(2*r+1+m).toNat-1-(r+1).toNat,G,W,?_,.inl (by omega)⟩
  rw [Nat.one_mul]
  refine ⟨P,?_,by intro v;have := (mark.inj v).2;omega⟩
  rw [←show (2*r+1+m).toNat-1=r.toNat+1+(2*r.toNat+2) by omega]
  exact Q

/-- Four or more extra columns. The respective cap arcs can be
chosen independently before the switching step. -/
theorem more (r m : Int) (h : 6≤r) (lo : r+3<m) (hi : m≤2*r) :
    EndBand r.toNat (2*r+1+m).toNat 0 2 (2*r.toNat) ∧
    EndBand r.toNat (2*r+1+m).toNat 1 (2+(r.toNat+1)) (2*r.toNat) := by
  obtain ⟨D⟩ := design h (m:=m) (a:=0) (by omega) hi (by decide) (by decide) (by omega)
  obtain ⟨s,A,H⟩ := D.realize
  obtain ⟨E⟩ := design h (m:=m) (a:=1) (by omega) hi (by decide) (by decide) (by omega)
  obtain ⟨t,B,G⟩ := E.realize
  have x := H.band (D.first s rfl lo) (by decide) (by omega) (by simp) (by decide)
  have y := G.band (E.last t rfl lo) (by omega) (by omega) (by simp) (by omega)
  rw [show (r+3).toNat=2+(r.toNat+1) by omega] at y
  rw [show (2*r).toNat=2*r.toNat by omega] at x y
  exact ⟨x,y⟩

theorem inlet {r n : Nat} (hr : 6≤r) (lo : 3*r+4≤n) (hi : n≤4*r+1) :
    TwoLists r n ∧ ClosedSeed r n := by
  let m : Int := n-2*(r:Int)-1
  have q : (2*(r:Int)+1+m).toNat=n := by unfold m;omega
  by_cases e : m=(r:Int)+3
  · obtain ⟨a,b⟩ := just r m (by omega) e
    rw [q,Int.toNat_natCast] at a b
    rw [←Nat.zero_add (r+1)] at b
    exact end_seed (by omega) a b
  obtain ⟨a,b⟩ := more r m (by omega) (by unfold m at e ⊢;omega) (by unfold m;omega)
  rw [q,Int.toNat_natCast] at a b
  exact end_seed (by omega) a b

end Thin.Fold
