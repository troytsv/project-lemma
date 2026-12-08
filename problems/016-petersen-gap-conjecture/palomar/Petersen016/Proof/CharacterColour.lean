module

public import Petersen016.Proof.CharacterDefs

@[expose] public section

namespace PetersenGap.Character

/-- Colour an integer index by the third of the circle containing its phase. -/
def shade (n : ℕ) (q : ℤ) (i : ℕ) : Fin 3 :=
  ⟨(((3*q*(i:ℤ))/(n:ℤ))%3).toNat, by
    have := Int.emod_lt_of_pos ((3*q*(i:ℤ))/(n:ℤ)) (by decide : (0:ℤ)<3)
    omega⟩

theorem shade_period {n : ℕ} (hn : 0 < n) (q : ℤ) (i : ℕ) :
    shade n q (i%n) = shade n q i := by
  have h : (↑(i%n) : ℤ) + ↑(i/n)*(n:ℤ) = i := by
    exact_mod_cast (show i%n+(i/n)*n=i by rw [Nat.mul_comm (i/n) n, Nat.mod_add_div])
  have e : 3*q*(i:ℤ) = 3*q*(↑(i%n):ℤ) + (3*q*(↑(i/n):ℤ))*(n:ℤ) := by
    linear_combination 3*q*h.symm
  apply Fin.ext
  dsimp [shade]
  rw [e, Int.add_mul_ediv_right _ _ (by exact_mod_cast (Nat.ne_of_gt hn))]
  rw [show 3*q*(↑(i/n):ℤ)=3*(q*(↑(i/n):ℤ)) by ring, Int.add_mul_emod_self_left]
  norm_cast

theorem shade_jump {n d : ℕ} (hn : 0<n) (q : ℤ)
    (h : Separated n ((d:ℤ)*q)) (i : ℕ) : shade n q i ≠ shade n q (i+d) := by
  obtain ⟨t, hlo,hhi⟩ := h
  let a := 3*q*(i:ℤ)
  let b := 3*q*((i+d:ℕ):ℤ)
  let z := b/(n:ℤ)-a/(n:ℤ)-3*t
  have N : (0:ℤ)<n := by exact_mod_cast hn
  have E : z*(n:ℤ) = 3*((d:ℤ)*q-t*n) + a%n - b%n := by
    dsimp [z]
    have ha := Int.emod_add_ediv_mul a (n:ℤ)
    have hb := Int.emod_add_ediv_mul b (n:ℤ)
    have hab : b-a=3*(d:ℤ)*q := by dsimp [a,b]; ring
    linear_combination hb-ha+hab
  have a0 := Int.emod_nonneg a (ne_of_gt N)
  have a1 := Int.emod_lt_of_pos a N
  have b0 := Int.emod_nonneg b (ne_of_gt N)
  have b1 := Int.emod_lt_of_pos b N
  have Z0 : 0 < z := by
    by_contra! hz
    have := mul_nonpos_of_nonpos_of_nonneg hz N.le
    omega
  have Z3 : z < 3 := by
    by_contra! hz
    have := mul_le_mul_of_nonneg_right hz N.le
    omega
  intro he
  have hh := congrArg Fin.val he
  change ((a/(n:ℤ))%3).toNat = ((b/(n:ℤ))%3).toNat at hh
  dsimp [z] at Z0 Z3
  omega

end PetersenGap.Character

