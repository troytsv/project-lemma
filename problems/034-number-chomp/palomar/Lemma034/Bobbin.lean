module

public import Lemma034.BobbinSplit

@[expose] public section

namespace Chomp.Loom.Bobbin

/-- The next interval starts at the old cap and has more room than the
    number of pairs of words even if no forbidden values coincide. -/
theorem reserve (n : Nat) : cost n + (n+2)^48 < cost (n+1) := by
  have step : 4*(n+1)+4 = 4*n+4+4 := by omega
  have pos : 0 < 4*n+4 := by omega
  have many : (n+2)^48 ≤ (4*n+4)^51 :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) 48)
      (Nat.pow_le_pow_right pos (by decide))
  have spare : (n+2)^48 < (4*n+4)^51 * 4 := by
    have h : 0 < (4*n+4)^51 := Nat.pow_pos pos
    omega
  unfold cost
  rw [step, Nat.pow_succ (4*n+4) 51, Nat.pow_succ (4*n+4+4) 51]
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.le_add_right (4*n+4) 4) 51))
  rw [Nat.mul_add _ (4*n+4) 4]
  exact Nat.add_lt_add_left spare _

def extend {n : Nat} (f : Names n) (x : Nat) (lo : cost n ≤ x) (hi : x < cost (n+1))
    (fresh : x ∉ forbidden f.val n) : Names (n+1) where
  val := push f.val n x
  cap := by
    intro i h
    unfold push
    split
    · exact hi
    · exact Nat.lt_trans (f.cap i (by omega)) (Nat.lt_of_le_of_lt lo hi)
  strict := by
    intro i j ij hj
    have pin : i < n := by omega
    rw [push, ite_eq_right (Nat.ne_of_lt pin), push]
    split
    · exact Nat.lt_of_lt_of_le (f.cap _ pin) lo
    · exact f.strict i j ij (by omega)
  free := preserve f fresh

def grow {n : Nat} (f : Names n) : Names (n+1) :=
  let bad := forbidden f.val n
  let x := skip (cost n) bad bad.length
  have fresh := skip_spec (cost n) bad bad.length (Nat.le_refl _)
  extend f x fresh.1
    (Nat.lt_of_le_of_lt (Nat.le_trans fresh.2.1
      (Nat.add_le_add_left (forbidden_length f.val n) _)) (reserve n)) fresh.2.2

def blank : Names 0 where
  val := fun _ => 0
  cap := by intro i h; omega
  strict := by intro i j _ h; omega
  free := by
    intro a b _ _ ha hb _ h
    cases a with
    | cons i _ => exact False.elim (Nat.not_lt_zero i (ha i List.mem_cons_self))
    | nil =>
      cases b with
      | cons j _ => exact False.elim (Nat.not_lt_zero j (hb j List.mem_cons_self))
      | nil => rfl

/-- A constructive greedy assignment for every finite alphabet. -/
def names : (N : Nat) → Names N
  | 0 => blank
  | n+1 => grow (names n)

theorem exists_names (N : Nat) : Nonempty (Names N) := ⟨names N⟩

end Chomp.Loom.Bobbin
