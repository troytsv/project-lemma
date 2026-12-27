module

public import Lemma034.FirstGap

@[expose] public section

namespace Chomp.Series
variable {b : Nat}

theorem less_pack {a c u v : Nat} (lt : a<c) (lo : u<b) :
    a*b+u < c*b+v := by
  have t := Nat.mul_le_mul_right b (by omega : a+1≤c)
  rw [Nat.succ_mul] at t
  omega

theorem unpack {a c u v : Nat} (lo : u<b) (hi : v<b) (e : a*b+u=c*b+v) :
    a=c ∧ u=v := by
  have r : a=c := by
    rcases Nat.lt_trichotomy a c with q|q|q
    · exact False.elim ((Nat.ne_of_lt (less_pack (v:=v) q lo)) e)
    · exact q
    · exact False.elim ((Nat.ne_of_lt (less_pack (v:=u) q hi)) e.symm)
  subst c
  exact ⟨rfl,by omega⟩

end Chomp.Series
