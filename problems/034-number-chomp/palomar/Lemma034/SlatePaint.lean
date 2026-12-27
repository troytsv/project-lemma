module

public import Lemma034.SlateLift

@[expose] public section

namespace Chomp.Table
open Numbers Series Fan Exchange Box Spikes Actual Fence Garden Band Circuit
variable {S C D E W T X M G U V A B : Pool} {J d m N x y i j k p q r a b : Nat}
variable {L I R : List Nat} {f g w v h : Nat → Nat}
variable {P Y : Bool → Pool} {K : Chain.Arena} {Z : Chain.Net}
def rise (n : Nat) (f : Nat → Nat) : Nat → Nat := fun i => n+f (i-n)

theorem rise_step {n : Nat} : rise n f (n+i)=n+f i := by simp [rise]

namespace Roster
variable (u : Roster E T C D J f g w) (l : Site S E W T J d m)
include u l

theorem coloring :
    Balance S (endN J d m) (push (top J m) f) (push (bot J m) g) (rise (bot J m) w) := by
  refine ⟨l.lowId u.mark,?_,?_⟩
  · intro i t
    exact ⟨(l.live (u.mark.1 _ t)).1,fun j a =>
      (l.row (u.mark.1 i t) (u.pos.1 j a)).trans (u.alone i t j a)⟩
  intro x _ a z
  rw [push_read] at a z
  obtain ⟨p,e,rfl⟩ := l.on_grid a.1 u.inT a.2
  obtain ⟨o,n,b,c,y⟩ := u.pair _ e ((l.reachesAt e u.inT).mp a.2) (fun t => z (shift_test.mpr t))
  rw [rise_step,rise_step,push_read,shift_test,b]
  exact ⟨l.bdL o,fun t => n (Nat.add_left_cancel t),rfl,c,(l.live o).1,fun i t =>
    (l.row e (u.pos.1 i t)).trans ((y i t).trans (l.row o (u.pos.1 i t)).symm)⟩

theorem pattern : Pattern S (see (push (top J m) f) tags)
    (shift (top J m) C) (shift (top J m) D) (endN J d m) :=
  (u.frame l).pattern (u.coloring l)

end Roster
end Chomp.Table
