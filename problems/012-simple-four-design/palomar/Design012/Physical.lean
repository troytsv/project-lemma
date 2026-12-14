module

public import Design012.Result

@[expose] public section

namespace Design13

/-- A subset of the labelled thirteen points is its 13-bit characteristic vector. -/
abbrev PointSet := Fin 8192

def pointSet (n : Nat) : PointSet := ⟨n % 8192, Nat.mod_lt _ (by decide)⟩

def fiveCycle (s : PointSet) : PointSet := pointSet (rotate s.val)

/-- A Boolean characteristic function specifies a simple block family. Only its values
    on six-subsets occur when testing the four-subset incidence equations. -/
def FourDesign (blocks : PointSet → Bool) : Prop := IsDesign (fun n => blocks (pointSet n))

theorem physical_exclusion (blocks : PointSet → Bool) (hd : FourDesign blocks)
    (hs : ∀ s, blocks (fiveCycle s) = blocks s) : False := by
  apply no_single_five_cycle (fun n => blocks (pointSet n)) hd
  intro n
  have commutes : pointSet (rotate n) = fiveCycle (pointSet n) := by
    apply Fin.ext
    change (rotate n) % 8192 = (rotate (n % 8192)) % 8192
    have decomp : rotate n = rotate (n % 8192) + 8192 * (n / 32 / 256) := by
      unfold rotate
      rw [Nat.mod_mod_of_dvd n (by decide : 16 ∣ 8192),
        Nat.mod_mod_of_dvd n (by decide : 32 ∣ 8192)]
      have hd32 : n % 8192 / 32 = n / 32 % 256 := Nat.mod_mul_right_div_self n 32 256
      rw [hd32]
      have h := Nat.div_add_mod (n / 32) 256
      omega
    rw [decomp, Nat.add_mul_mod_self_left]
  rw [commutes]
  exact hs _

#print axioms physical_exclusion

end Design13
