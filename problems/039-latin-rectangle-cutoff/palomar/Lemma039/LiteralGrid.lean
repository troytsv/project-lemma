module

public import Lemma039.Pair

@[expose] public section

open Finset
namespace LatinGrid
variable {m : ℕ} [NeZero m]

theorem lag_nat (j l : ℕ) :
    lag (j:ZMod m) l = m.gcd ((j:ℤ)-l).natAbs := by
  have step {a b : ℕ} (hab : b ≤ a) :
      lag (a:ZMod m) b = m.gcd ((a:ℤ)-b).natAbs := by
    have he : ((a:ℤ)-b).natAbs = a - b := by omega
    rw [lag, ← Nat.cast_sub hab, ZMod.val_natCast, he, Nat.gcd_comm m]
    exact Nat.ModEq.gcd_eq (show (a-b)%m ≡ a-b [MOD m] from Nat.mod_mod _ _)
  rcases le_total l j with h | h
  · exact step h
  · rw [lag_comm, step h, ← Int.natAbs_neg ((l:ℤ)-j), neg_sub]

/-- Original start/slope indices in [0,m), with arbitrary row labels. -/
theorem literal_pair (j l x y : ℕ) (hx : x < m) (hy : y < m) :
    #{p ∈ range m ×ˢ range m | (p.1 + j*p.2)%m = x ∧ (p.1 + l*p.2)%m = y} =
      let d := m.gcd ((j:ℤ)-l).natAbs
      if x % d = y % d then d else 0 := by
  have h := pair_law (j:ZMod m) l x y
  rw [lag_nat, ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at h
  have eq (a t u v : ℕ) (ht : t < m) :
      atRow (a:ZMod m) (u,v) = (t:ZMod m) ↔ (u+a*v)%m = t := by
    change ↑u + (a:ZMod m)*↑v = ↑t ↔ _
    rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ht]
  refine Eq.trans ?_ h
  apply card_nbij' (fun p => ((p.1:ZMod m),(p.2:ZMod m))) (fun p => (p.1.val,p.2.val))
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (eq j x _ _ hx).mpr (mem_filter.mp hp).2.1,
      (eq l y _ _ hy).mpr (mem_filter.mp hp).2.2⟩
  · intro p hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr p.1.val_lt,
      mem_range.mpr p.2.val_lt⟩,(eq j x _ _ hx).mp ?_, (eq l y _ _ hy).mp ?_⟩
    · simpa only [ZMod.natCast_zmod_val] using (mem_filter.mp hp).2.1
    · simpa only [ZMod.natCast_zmod_val] using (mem_filter.mp hp).2.2
  · intro p hp
    have h₀ := mem_product.mp (mem_filter.mp hp).1
    exact Prod.ext (ZMod.val_natCast_of_lt (mem_range.mp h₀.1))
      (ZMod.val_natCast_of_lt (mem_range.mp h₀.2))
  · intro p _
    exact Prod.ext (ZMod.natCast_zmod_val p.1) (ZMod.natCast_zmod_val p.2)

end LatinGrid

