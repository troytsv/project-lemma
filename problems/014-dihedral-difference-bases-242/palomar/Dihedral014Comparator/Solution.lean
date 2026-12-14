module

public import Dihedral014.Physical014
public import Dihedral014.Spec014
public import Dihedral014.Subgroup014
public import Dihedral014.SubgroupSpec014
public import Dihedral014.SpanSpec014
public import Dihedral014.SpanResults014
public import Dihedral014.Order242
public import Dihedral014.CosetSpec014

@[expose] public section

/-- The order-242 lower bound, inherited from the prime-square theorem. -/
theorem Dihedral014Comparator.physical_lower : Spec014.lower :=
  Dihedral014.lower

/-- An explicit upper bound at order 242. -/
theorem Dihedral014Comparator.physical_upper : Spec014.upper :=
  Dihedral014.upper

/-- Theorem 1, unrestricted interval. -/
theorem Dihedral014Comparator.physical_interval : Spec014.interval :=
  Dihedral014.interval

/-- The reduction from a physical rotation coset to a normalized list of reflection exponents. -/
theorem Dihedral014Comparator.physical_subgroup_normalization : Spec014.subgroupBridge :=
  Dihedral014.subgroup_bridge

/-- Theorem 2, uniform finite bound on progression holes. -/
theorem Dihedral014Comparator.uniform_physical_progression_span : SpanSpec014.Uniform :=
  SpanResults014.uniform

/-- Theorem 2, explicit threshold for the asymptotic bound. -/
theorem Dihedral014Comparator.asymptotic_physical_progression_span : SpanSpec014.Asymptotic :=
  SpanResults014.asymptotic

/-- Theorem 3, all six order-242 component bounds. -/
theorem Dihedral014Comparator.order_242_physical_progression_spans : SpanSpec014.Order242 :=
  SpanResults014.order242

/-- The finite difference obstruction for every choice of nine digits. -/
theorem Dihedral014Comparator.normalized_grid_exclusion : Spec014.normalizedFailure :=
  Normalized014.normalized_missing

/-- A physical basis of size 23 cannot have a full rotation coset as its rotation component. -/
theorem Dihedral014Comparator.physical_coset_exclusion : Spec014.subgroupConclusion :=
  Dihedral014.no_coset_basis

/-- Theorem 1, exact minimum in the rotation-coset class. -/
theorem Dihedral014Comparator.exact_coset_minimum :
    IsLeast {k : ℕ | ∃ S : Finset (DihedralGroup 121),
      S.card = k ∧ (∀ g : DihedralGroup 121, ∃ a ∈ S, ∃ b ∈ S, a*b⁻¹=g) ∧
        ∃ q : ZMod 11, ∀ i : ZMod 121, DihedralGroup.r i ∈ S ↔
          (i.val : ZMod 11) = q} 24 :=
  Dihedral014.coset_minimum
