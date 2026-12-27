module

public import Lemma034.SlateTwins

@[expose] public section

namespace Chomp.Table
open Numbers Series Fan Exchange Box Spikes Actual Fence Garden Band Circuit
variable {S C D E W T X M G U V A B : Pool} {J d m N x y i j k p q r a b : Nat}
variable {L I R : List Nat} {f g w v h : Nat → Nat}
variable {P Y : Bool → Pool} {K : Chain.Arena} {Z : Chain.Net}
namespace Roster
variable (u : Roster E T C D J f g w) (l : Site S E W T J d m) (o : Ordinary E C D X M f h)
include u l o

theorem deck : ∃ F : Nat → Nat,
    Deck S (apery S m) (see (push (top J m) f) tags)
      (shift (top J m) C) (shift (top J m) D)
      (shift (bot J m) X) (packet S E M J m) (endN J d m) F := by
  obtain ⟨F,r⟩ := u.matched l o
  refine ⟨F,u.pattern l,⟨l.down,l.thin,u.layout l,fun _ => id,fun _ => id⟩,
    ?_,?_,?_,fun _ => u.other l o,fun _ => u.leftOver l o,r⟩
  · rw [l.amount u.left]; exact u.cnt
  · rw [l.amount u.right]; exact u.dnt
  rintro _ ⟨p,e,rfl⟩
  obtain ⟨t,a,b⟩ := o.active _ e
  rw [push_read]
  exact ⟨l.live t,l.blind t u.inT a,l.blind t u.right b⟩
end Roster
end Chomp.Table
