module

public import Lemma034.SlateEyes

@[expose] public section

namespace Chomp.Table
open Numbers Series Fan Exchange Box Spikes Actual Fence Garden Band Circuit
variable {S C D E W T X M G U V A B : Pool} {J d m N x y i j k p q r a b : Nat}
variable {L I R : List Nat} {f g w v h : Nat → Nat}
variable {P Y : Bool → Pool} {K : Chain.Arena} {Z : Chain.Net}
namespace Roster
variable (u : Roster E T C D J f g w) (l : Site S E W T J d m)
include u l

theorem layout :
    Garden.layout S (apery S m) (see (push (top J m) f) tags)
      (shift (top J m) C) (shift (top J m) D) := by
  intro x
  rw [l.cells,push_read]
  constructor
  · rintro ⟨i,r,rfl⟩
    rw [shift_test,shift_test,shift_test]
    exact (u.table _).mp r
  rintro (⟨i,t,rfl⟩|⟨i,t,rfl⟩|⟨i,t,rfl⟩)
  · exact ⟨_,u.inT i t,rfl⟩
  · exact ⟨_,u.left i t,rfl⟩
  exact ⟨_,u.right i t,rfl⟩

theorem translate (a : reads E C D f p R) :
    trace S (shift (top J m) C) (shift (top J m) D)
      (push (top J m) f) (bot J m+p) R := by
  refine ⟨(l.live a.1).1,?_,?_,?_⟩
  · exact fun i t => (l.row a.1 (u.pos.1 i t)).trans (a.2.1 i t)
  · rintro _ ⟨i,t,rfl⟩
    exact (l.row a.1 (u.left i t)).trans (a.2.2.1 i t)
  rintro _ ⟨i,t,rfl⟩
  exact (l.row a.1 (u.right i t)).trans (a.2.2.2 i t)

theorem frame : Frame S (shift (top J m) C) (shift (top J m) D)
    (endN J d m) (push (top J m) f) := by
  refine ⟨l.highId u.pos,?_,?_,sameShift u.cd,?_,?_,?_⟩
  · rw [push_read]; exact sameShift u.wc
  · rw [push_read]; exact sameShift u.wd
  · intro R t
    obtain ⟨p,a⟩ := u.has R t
    exact ⟨_,u.translate l a⟩
  · intro x a
    rw [push_read] at a
    obtain ⟨p,z,rfl⟩ := l.on_grid a.1 u.inT a.2
    obtain ⟨R,t,c⟩ := u.all p z ((l.reachesAt z u.inT).mp a.2)
    exact ⟨R,t,u.translate l c⟩
  intro x a b c e
  rw [push_read] at b
  obtain ⟨p,z,rfl⟩ := l.on_grid a u.left c
  exact u.sides p z (fun r => b ((l.reachesAt z u.inT).mpr r))
    ((l.reachesAt z u.left).mp c) ((l.reachesAt z u.right).mp e)

end Roster
end Chomp.Table
