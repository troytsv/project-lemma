module

public import Lemma034.CardWing

@[expose] public section

namespace Chomp.Table
open Numbers Series Fan Exchange Box Spikes Actual Fence Garden Band Circuit
variable {S C D E W T X M G U V A B : Pool} {J d m N x y i j k p q r a b : Nat}
variable {L I R : List Nat} {f g w v h : Nat → Nat}
variable {P Y : Bool → Pool} {K : Chain.Arena} {Z : Chain.Net}
abbrev top (J m : Nat) := 2*m+48*J
abbrev bot (J m : Nat) := m+24*J
abbrev endN (J d m : Nat) := 2*m+78*J+d

def push (n : Nat) (f : Nat → Nat) : Nat → Nat := fun i => n+f i

structure Site (S E W T : Pool) (J d m : Nat) : Prop where
  loc : Layout E W T J d
  here : S=game J m E W
  even : m%2=0
  pad : 78*J+d≤m

namespace Site

theorem cap : endAt m (54*J) (24*J+d)=endN J d m := by unfold endAt endN;omega

variable (l : Site S E W T J d m)
include l

theorem base : Band.Base S (bands J E W) m (54*J) (24*J+d) := by
  rw [l.here]
  exact l.loc.base l.even l.pad

theorem rail : Rail S m (endN J d m) := by rw [← cap]; exact l.base.rail

theorem down : Down S (apery S m) (endN J d m) :=
  cleared l.rail.g l.rail.early

theorem thin : Row S (apery S m) := by
  have := l.pad
  exact shallow l.rail.g l.down (by unfold endN;omega)

theorem cells : High S (apery S m) x ↔ shift (top J m) T x := by
  rw [l.here]
  exact l.loc.relations l.even l.pad

theorem label : trigger S m (endN J d m) x ↔ shift (bot J m) E x := by
  rw [l.here]
  exact l.loc.openingRows l.even l.pad

theorem row (u : E p) (t : T i) :
    above S (bot J m+p) (top J m+i) ↔ hits E p i := by
  rw [l.here]
  exact l.loc.rowAt l.even l.pad u t

theorem live (u : E p) : low S (apery S m) (bot J m+p) := by
  have v := l.label.mpr ⟨_,u,rfl⟩
  exact ⟨v.1,(live_atom v.1 l.rail.g.basic v.2.1).1⟩

theorem named (u : Atom S p) (t : T i) (a : above S p (top J m+i)) :
    shift (bot J m) E p := by
  have v := (l.cells (x:=top J m+i)).mpr ⟨_,t,rfl⟩
  have e : p≠m := fun h => v.1.1.2 (h ▸ a)
  apply l.label.mp
  rw [← cap]
  exact l.base.triggered u e ⟨⟨⟨v.1.1.1,v.1.2⟩,v.2⟩,v.1.1.2⟩ a

theorem amount (s : subset U T) :
    num (endN J d m) (shift (top J m) U)=num (6*J) U :=
  shift_count (by unfold top endN;omega) (fun _ _ => Iff.rfl)
    (fun i t => by have := l.loc.tRange (s i t);omega)

theorem number (s : subset U E) :
    num (endN J d m) (shift (bot J m) U)=num (6*J) U :=
  shift_count (by unfold bot endN;omega) (fun _ _ => Iff.rfl)
    (fun i t => by have := l.loc.low i (s i t);omega)

end Site
end Chomp.Table
