import LatinRepairRate

/-! An infinite control at height exactly two thirds. These permutation rows
collide, and every old admissible sparsity scale fails. No small raw score
is asserted for this family. -/
open LatinGrid LatinRectangle Finset
namespace LatinRepair.Triples
variable {z : ℕ}

def col (i : Fin (24*z)) (x : Fin (36*z)) : Fin (36*z) :=
  ⟨(x.val + 4*(i.val/3)) % (36*z), Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

theorem injective (i : Fin (24*z)) : Function.Injective (col i) := by
  intro x y h
  have he : x.val + 4*(i.val/3) ≡ y.val + 4*(i.val/3) [MOD 36*z] := congrArg Fin.val h
  have hm := Nat.ModEq.add_right_cancel' _ he
  unfold Nat.ModEq at hm
  rw [Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at hm
  exact Fin.ext hm

noncomputable def rows (z : ℕ) : Layout (24*z) (36*z) :=
  fun i => Equiv.ofBijective (col i) (Finite.injective_iff_bijective.mp (injective i))

theorem repeated (hz : 0 < z) :
    ∃ i j : Fin (24*z), i ≠ j ∧ rows z i = rows z j := by
  refine ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp,?_⟩
  ext x
  change (x.val + 4*(0/3)) % (36*z) = (x.val + 4*(1/3)) % (36*z)
  rw [show (0:ℕ)/3 = 1/3 by decide]

theorem residue (i : Fin (24*z)) (x : Fin (36*z)) :
    (col i x).val % 4 = x.val % 4 := by
  have h : 4 ∣ 36*z := dvd_mul_of_dvd_left (by decide) _
  change ((x.val + 4*(i.val/3)) % (36*z)) % 4 = _
  rw [Nat.mod_mod_of_dvd _ h]
  omega

/-- Each block of four consecutive positions accommodates at most one triple. -/
theorem triples (x : Fin (36*z)) (a b : ℕ) :
    #(univ.filter (fun i => a ≤ (col i x).val ∧ (col i x).val < b)) ≤
      3*((b-a+3)/4) := by
  rw [← card_range (3*((b-a+3)/4))]
  apply card_le_card_of_injOn (fun i => 3*(((col i x).val-a)/4) + i.val%3)
  · intro i hi
    have h := (mem_filter.mp hi).2
    apply mem_range.mpr
    dsimp only
    omega
  intro i hi j hj h
  dsimp only at h
  have u := (mem_filter.mp hi).2
  have v := (mem_filter.mp hj).2
  have h₁ := residue i x
  have h₂ := residue j x
  have he : (col i x).val = (col j x).val := by omega
  have eq : x.val + 4*(i.val/3) ≡ x.val + 4*(j.val/3) [MOD 36*z] := he
  have hm := Nat.ModEq.add_left_cancel' _ eq
  unfold Nat.ModEq at hm
  rw [Nat.mod_eq_of_lt (show 4*(i.val/3) < 36*z by omega),
      Nat.mod_eq_of_lt (show 4*(j.val/3) < 36*z by omega)] at hm
  exact Fin.ext (by omega)

theorem affine (x : Fin (36*z)) (a b : ℕ) (hab : a ≤ b) :
    window (rows z) x a b ≤ (3/4:ℚ)*((b:ℚ)-a) + 9/4 := by
  let m := #(univ.filter (fun i => a ≤ (col i x).val ∧ (col i x).val < b))
  have h : 4*m + 3*a ≤ 3*b + 9 := by
    have := triples x a b
    unfold m
    omega
  have e : window (rows z) x a b = (m:ℚ) := by
    unfold window
    rw [sum_boole]
    rfl
  rw [e]
  have hv : 4*(m:ℚ) + 3*a ≤ 3*b + 9 := by exact_mod_cast h
  linarith only [hv]

theorem mass (hz : 0 < z) :
    window (rows z) ⟨0,by omega⟩ 0 (32*z) = (24*z:ℕ) := by
  let x : Fin (36*z) := ⟨0,by omega⟩
  have h (i : Fin (24*z)) : (rows z i x).val < 32*z := by
    change (0 + 4*(i.val/3)) % (36*z) < 32*z
    rw [Nat.mod_eq_of_lt (by omega : 0 + 4*(i.val/3) < 36*z)]
    omega
  change window (rows z) x 0 (32*z) = _
  simp only [window, Nat.zero_le,true_and, h, ite_true, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

theorem no_sparse {u : ℕ} (hz : 0 < z) (hu : 1300*u ≤ 2*z) : ¬Sparse u (rows z) := by
  intro sp
  have hw := sp ⟨0,by omega⟩ 0 (32*z) (by omega) (by omega)
  rw [mass hz,Nat.cast_zero,sub_zero] at hw
  have dp : 0 < ((36*z:ℕ):ℚ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < 36*z by omega))
  have d : density (24*z) (36*z) ≤ 24/35 := by
    rw [density,div_le_iff₀ dp]
    push_cast
    linarith only [show 1 ≤ (z:ℚ) by exact_mod_cast hz]
  push_cast at hw
  linarith only [hw,mul_le_mul_of_nonneg_right d (show 0 ≤ (z:ℚ) by positivity),
    show 1300*(u:ℚ) ≤ 2*z by exact_mod_cast hu,show 0 < (z:ℚ) by exact_mod_cast hz]

theorem excludes_old (hz : 0 < z) {p u : ℕ} (hp : 2 ≤ p)
    (g : Strip (36*z) (width p u)) : ¬Sparse u (rows z) := by
  apply no_sparse hz
  have h : 4*width p u ≤ 36*z := by
    have ha := Nat.mul_le_mul_right (width p u) g.many
    have hb := g.room
    omega
  have hi := Nat.mul_le_mul_right u
    (Nat.mul_le_mul_left 262144 (Nat.pow_le_pow_left hp 2))
  unfold width at h
  omega

/-- Uniformly subcubic repair cost even though the earlier Strip.joint
sparsity hypothesis cannot hold for these inputs. The test concerns the
cost of the repair, and does not bound the raw imbalance by little-oh. -/
theorem scaled (L : ℕ) (hl : 112 ≤ L) :
    let z := L^4
    let P := rows z
    (∃ i j, i ≠ j ∧ P i = P j) ∧
    (∀ p u : ℕ, 2 ≤ p → Strip (36*z) (width p u) → ¬Sparse u P) ∧
    Capacity P 4 (3*L) ∧
    (∃ R : Rectangle (24*z) (36*z), Good P R (5*L^2) (width 4 (3*L)) ∧
      |imbalance R - raw P| / ((36*z:ℕ):ℚ)^3 ≤
        (80/3:ℚ)*2^44/(L:ℚ)^2 + (5/2:ℚ)*2^22/L) := by
  let z := L^4
  let P := rows z
  have hp : 0 < L := by omega
  have hz : 0 < z := pow_pos hp _
  have hw : 4 * width 4 (3*L) ≤ 36*z := by
    have hh : 4 * (262144 * 4^2 * 3) ≤ 36*L^3 :=
      (by decide : 4 * (262144 * 4^2 * 3) ≤ 36*112^3).trans
        (Nat.mul_le_mul_left 36 (Nat.pow_le_pow_left hl 3))
    calc
      _ = 4 * (262144 * 4^2 * 3)*L := by unfold width; ring
      _ ≤ (36*L^3)*L := Nat.mul_le_mul_right L hh
      _ = 36*z := by unfold z; ring
  have hn : 36*z ≤ (3*L)^4 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide : 36 ≤ 3^4)
  have hk : 24*z ≤ (5*L^2)^2 := by
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_right _ (by decide : 24 ≤ 5^2)
  have hs : 0 < 3*L := by omega
  have hc : Capacity P 4 (3*L) := by
    apply of_window (ρ:=3/4) (E:=9/4)
    · exact fun x a b h _ => affine x a b h
    · norm_num
    · have hv : 1 ≤ ((3*L:ℕ):ℚ) := by exact_mod_cast hs
      norm_num at hv ⊢
      linarith
  obtain ⟨R,hR⟩ := repair P hc (by decide) hs hw (power_budget hs hn) (by positivity) hk
  refine ⟨repeated hz,fun p u h g => excludes_old hz h g,hc,R,hR,?_⟩
  refine (div_le_div_of_nonneg_right hR.2.2 (by positivity : 0 ≤ ((36*z:ℕ):ℚ)^3)).trans_eq ?_
  unfold cost width z
  push_cast
  have hL : 0 < (L:ℚ) := by exact_mod_cast hp
  field_simp
  ring

end LatinRepair.Triples
