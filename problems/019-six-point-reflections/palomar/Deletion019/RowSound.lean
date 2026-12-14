module

public import Deletion019.AffineE

@[expose] public section

namespace Score27Pilot.E

variable {K : Type} [Field K]

private theorem cast_small_nonzero (p : ℕ) [CharP K p] (hp : p = 0 ∨ 29 ≤ p)
    {d : ℤ} (hd : d ≠ 0) (hb : d.natAbs ≤ 18) : (d : K) ≠ 0 := by
  intro hz
  have h := (CharP.intCast_eq_zero_iff K p d).mp hz
  rcases hp with rfl | hp
  · exact hd (by simpa using h)
  · have hdvd : p ∣ d.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hdvd
    omega

theorem same_zero (p : ℕ) [CharP K p] (hp : p = 0 ∨ 29 ≤ p) {r s : W} {x y : K}
    (h : same r s = true) (he : evalK K r x y = 0) : evalK K s x y = 0 := by
  simp only [same, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨hunit, hdet⟩, hc₁⟩, hc₂⟩ := h
  have hdetK := congrArg (fun n : ℤ => (n : K)) hdet
  have hc₁K := congrArg (fun n : ℤ => (n : K)) hc₁
  have hc₂K := congrArg (fun n : ℤ => (n : K)) hc₂
  unfold det at hdetK
  push_cast at hdetK hc₁K hc₂K
  rcases hunit with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hz : (r.1 : K) * evalK K s x y = 0 := by
      unfold evalK at he ⊢
      linear_combination y * hdetK + hc₁K + (s.1 : K) * he
    exact (mul_eq_zero.mp hz).resolve_left (cast_small_nonzero p hp ha hb)
  · have hz : (r.2.1 : K) * evalK K s x y = 0 := by
      unfold evalK at he ⊢
      linear_combination -x * hdetK + hc₂K + (s.2.1 : K) * he
    exact (mul_eq_zero.mp hz).resolve_left (cast_small_nonzero p hp ha hb)

theorem const_nonzero (p : ℕ) [CharP K p] (hp : p = 0 ∨ 29 ≤ p) {r : W} {x y : K}
    (h : (r.1 == 0 && r.2.1 == 0 && r.2.2 != 0 && r.2.2.natAbs ≤ 18) = true) :
    evalK K r x y ≠ 0 := by
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := h
  simpa [evalK, ha, hb] using cast_small_nonzero (K := K) p hp hc hd

#print axioms same_zero
#print axioms const_nonzero

end Score27Pilot.E
