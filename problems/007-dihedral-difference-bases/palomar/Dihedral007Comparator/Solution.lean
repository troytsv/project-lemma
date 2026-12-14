module

public import Dihedral007.Problem007

@[expose] public section

/-- For an odd prime p, any difference basis of the symmetries of a p²-gon has at least 2p+1 elements. -/
theorem Dihedral007Comparator.prime_square_bound (p : ℕ) (hp : p.Prime) (ho : Odd p)
    (S : Finset (DihedralGroup (p * p)))
    (cover : ∀ g : DihedralGroup (p * p), ∃ a ∈ S, ∃ b ∈ S, a * b⁻¹ = g) :
    2 * p + 1 ≤ S.card :=
  DihedralSquare.odd_prime_lower_bound p hp ho S.card ⟨S, rfl, cover⟩

/-- The minimum size for the 98 symmetries of a regular 49-gon is fifteen. -/
theorem Dihedral007Comparator.order_98 :
    IsLeast {k : ℕ | ∃ S : Finset (DihedralGroup 49), S.card = k ∧
      ∀ g : DihedralGroup 49, ∃ a ∈ S, ∃ b ∈ S, a * b⁻¹ = g} 15 :=
  DihedralSquare.exact_order_98
