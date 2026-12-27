module

public import Lemma034.SlatePaint

@[expose] public section

namespace Chomp.Table
open Numbers Series Fan Exchange Box Spikes Actual Fence Garden Band Circuit
variable {S C D E W T X M G U V A B : Pool} {J d m N x y i j k p q r a b : Nat}
variable {L I R : List Nat} {f g w v h : Nat → Nat}
variable {P Y : Bool → Pool} {K : Chain.Arena} {Z : Chain.Net}
def blank (S E : Pool) (J m : Nat) : Pool :=
  diff (low S (apery S m)) (shift (bot J m) E)

theorem Roster.odd (u : Roster E T C D J f g w) (t : Layout E W T J d) :
    num (6*J) T%2=1 := by
  have c := u.cnt
  have r := u.dnt
  have y := add2 u.cd (C:=un C D) (fun _ => Iff.rfl) (6*J)
  have z : apart (see f tags) (un C D) := fun _ b v => v.elim (u.wc _ b) (u.wd _ b)
  have := add2 z u.table (6*J)
  have v : Marks f (6*J) tags :=
    ⟨fun i e => by have := t.tRange (u.pos.1 i e);omega,u.pos.2⟩
  have e : num (6*J) (see f tags)=9 := v.size tag_ok.1
  omega

namespace Site
variable (l : Site S E W T J d m)
include l

theorem under (e : shift (bot J m) E p) : low S (apery S m) p := by
  obtain ⟨p,u,rfl⟩ := e
  exact l.live u

theorem blank_count :
    num (endN J d m) (blank S E J m) + num (6*J) E + num (6*J) T + 1=m := by
  have a := quota l.rail.g (atom_m l.rail.g) l.rail.limit
  have z := l.base.count
  rw [cap,l.loc.number] at z
  have eq := splitNum (endN J d m) (low S (apery S m)) (shift (bot J m) E)
  have sub : num (endN J d m) (fun p => low S (apery S m) p ∧ shift (bot J m) E p)
      =num (6*J) E := by
    rw [← l.number (U:=E) (fun _ => id)]
    exact counted fun _ _ => ⟨And.right,fun b => ⟨l.under b,b⟩⟩
  rw [sub] at eq
  unfold blank Circuit.diff
  omega

theorem mates (o : num (6*J) T%2=1) (p : num (6*J) E%2=0) :
    ∃ h, pairOn (blank S E J m) h := by
  have := l.blank_count
  have := l.even
  exact can_pair (N:=endN J d m) (fun i t => l.down.bd t.1.2) (by omega)

end Site
end Chomp.Table
