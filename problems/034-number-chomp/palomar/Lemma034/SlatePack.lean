module

public import Lemma034.SlateBlank

@[expose] public section

namespace Chomp.Table
open Numbers Series Fan Exchange Box Spikes Actual Fence Garden Band Circuit
variable {S C D E W T X M G U V A B : Pool} {J d m N x y i j k p q r a b : Nat}
variable {L I R : List Nat} {f g w v h : Nat → Nat}
variable {P Y : Bool → Pool} {K : Chain.Arena} {Z : Chain.Net}
def packet (S E M : Pool) (J m : Nat) : Pool :=
  un (shift (bot J m) M) (blank S E J m)

theorem out_of_sight (a : ignores S U p) : plain S U p :=
  fun i _ b _ t _ => False.elim (a i b t)

theorem shift_sub (z : subset U V) {n : Nat} : subset (shift n U) (shift n V) :=
  fun _ ⟨i,b,e⟩ => ⟨i,z _ b,e⟩

namespace Roster
variable (u : Roster E T C D J f g w) (l : Site S E W T J d m) (o : Ordinary E C D X M f h)
include u l o

theorem other (y : packet S E M J m x) :
    low S (apery S m) x ∧ ¬shift (bot J m) X x ∧
    ignores S (see (push (top J m) f) tags) x ∧
    plain S (shift (top J m) C) x ∧ plain S (shift (top J m) D) x := by
  rw [push_read]
  rcases y with ⟨p,v,rfl⟩|v
  · obtain ⟨a,b,c,e,r⟩ := o.priv p v
    rw [shift_test]
    exact ⟨l.live a,b,l.blind a u.inT c,l.distinct a u.left e,l.distinct a u.right r⟩
  have t := v.1.1
  exact ⟨v.1,fun a => v.2 (shift_sub (fun _ x => (o.active _ x).1) _ a),l.spare t u.inT v.2,
    out_of_sight (l.spare t u.left v.2),out_of_sight (l.spare t u.right v.2)⟩

theorem leftOver (a : low S (apery S m) x)
    (b : ¬underTop S (see (push (top J m) f) tags) x) (c : ¬shift (bot J m) X x) :
    clears S (shift (top J m) C) x ∨ clears S (shift (top J m) D) x ∨
      packet S E M J m x := by
  by_cases z : shift (bot J m) E x
  · obtain ⟨p,t,rfl⟩ := z
    rw [push_read,l.reachesAt t u.inT] at b
    rw [shift_test] at c
    rcases o.cover p t b c with j|j|j
    · exact .inl (l.covers t u.left j)
    · exact .inr (.inl (l.covers t u.right j))
    exact .inr (.inr (.inl ⟨p,j,rfl⟩))
  exact .inr (.inr (.inr ⟨a,z⟩))

end Roster
end Chomp.Table
