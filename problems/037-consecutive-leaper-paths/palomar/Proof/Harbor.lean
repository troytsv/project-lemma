module

public import Proof.Docks
public import Proof.Display
public import Proof.Seed

@[expose] public section

namespace Thin.Fold
open Site
variable {r m a k x d l y : Int} {D : Design r m a} {s : State} {A : Trace Site}

structure TraceOf (D : Design r m a) (s : State) (A : Trace Site) : Prop where
  spans : Strip r.toNat a.toNat 0 (2*r+1+m).toNat r.toNat A
  uses : ∀ ⦃p q⦄, D.network s p q → A.Edge (name r a (.inl p)) (name r a (.inr q))

theorem Design.realize (D : Design r m a) : ∃ s A, TraceOf D s A := by
  obtain ⟨s,A,g,h⟩ := D.room.ring D.marked D.regular D.connected
  exact ⟨s,A,g,h⟩

namespace TraceOf
variable (H : TraceOf D s A)
include H

theorem west : ∃ i, A.Edge (mark i 0) (aux 1 r.toNat) := by
  obtain ⟨i,e,h⟩ := D.west s
  have u := H.uses e
  simp only [name,h,Int.add_zero,Int.toNat_zero,Int.toNat_one] at u
  exact ⟨_,u⟩

theorem east : ∃ i, A.Edge (mark i (2*r+m).toNat) (aux 1 (r+m).toNat) := by
  obtain ⟨i,e,h⟩ := D.east s
  have u := H.uses e
  simp only [name,h,Int.toNat_one] at u
  exact ⟨_,u⟩

theorem link (p : D.port s k x d l y) (lo : 0≤x) (dist : 0<d) :
    A.Link (mark k.toNat x.toNat) (aux l.toNat (r+y).toNat)
      (mark k.toNat (x.toNat+d.toNat)) := by
  obtain ⟨i,j,u,v,o,q⟩ := p
  have U := H.uses u
  have V := H.uses v
  simp only [name,o] at U
  simp only [name,q,show (x+d).toNat=x.toNat+d.toNat by omega] at V
  exact ⟨U,V,by intro e;have := (mark.inj e).2;omega⟩

theorem band (p : D.port s k x d l y) (lo : 0≤x) (dist : 0<d)
    (i : k.toNat=a.toNat*r.toNat) (h : l.toNat≠1) :
    EndBand r.toNat (2*r+1+m).toNat a.toNat x.toNat d.toNat := by
  obtain ⟨z,w⟩ := H.west
  have q := H.link p lo dist
  rw [i] at q
  exact ⟨A,z,1,_,_,H.spans,w,q,.inl (Ne.symm h)⟩

end TraceOf
end Thin.Fold
