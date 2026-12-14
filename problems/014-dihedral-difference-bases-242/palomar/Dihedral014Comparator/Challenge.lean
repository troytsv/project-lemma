module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

namespace Spec014

/-- Some difference basis of the 121-gon has cardinality k. -/
def HasSize (k : ℕ) :=
  ∃ S : Finset (DihedralGroup 121), S.card = k ∧
    ∀ g : DihedralGroup 121, ∃ a ∈ S, ∃ b ∈ S, a * b⁻¹ = g

/-- Every attainable size at group order 242 is at least 23. -/
def lower := ∀ k : ℕ, HasSize k → 23 ≤ k
/-- There is a difference basis with 24 members at group order 242. -/
def upper := HasSize 24
/-- The unrestricted minimum is either 23 or 24. -/
def interval := 23 ≤ sInf {k : ℕ | HasSize k} ∧ sInf {k : ℕ | HasSize k} ≤ 24

end Spec014

namespace Spec014

/-- Every normalized list of twelve exponents misses a difference outside the order-eleven subgroup. -/
def normalizedFailure : Prop :=
  ∀ d : Fin 9 → Fin 11, ∃ t : Fin 121, t.val % 11 ≠ 0 ∧
    let L : List Nat := [0,11,1] ++ (List.finRange 9).map (fun i => i.val+2+11*(d i).val)
    ∀ a ∈ L, ∀ b ∈ L, (a+121-b)%121 ≠ t.val

/-- With an entire residue class as the rotation component, 23 motions cannot cover the group by quotients. -/
def subgroupConclusion : Prop :=
  ∀ S : Finset (DihedralGroup 121), S.card = 23 → ∀ q : ZMod 11,
    (∀ i : ZMod 121, DihedralGroup.r i ∈ S ↔
      ZMod.castHom (by decide : 11 ∣ 121) (ZMod 11) i = q) →
    ¬ (∀ g : DihedralGroup 121, ∃ a ∈ S, ∃ b ∈ S, a*b⁻¹ = g)

/-- The normalized difference obstruction suffices for the coset exclusion. -/
def subgroupBridge := normalizedFailure → subgroupConclusion

end Spec014

namespace CosetSpec014

/-- The least size among bases with precisely one full rotation coset is 24. -/
def minimum : Prop := IsLeast {k : ℕ | ∃ S : Finset (DihedralGroup 121),
  S.card = k ∧ (∀ g : DihedralGroup 121, ∃ a ∈ S, ∃ b ∈ S, a*b⁻¹=g) ∧
    ∃ q : ZMod 11, ∀ i : ZMod 121, DihedralGroup.r i ∈ S ↔
      ZMod.castHom (by decide : 11 ∣ 121) (ZMod 11) i = q} 24

end CosetSpec014

namespace SpanSpec014

open DihedralGroup

/-- Every group element is a quotient of two members of S. -/
def quotientsCover {n : ℕ} (S : Finset (DihedralGroup n)) : Prop :=
  ∀ g, ∃ x ∈ S, ∃ y ∈ S, x*y⁻¹=g

/-- False selects rotations and true selects reflections. The returned objects
    are the original group elements of S, rather than signed exponents. -/
noncomputable def selected {n : ℕ} (S : Finset (DihedralGroup n)) (side : Bool) : Finset (DihedralGroup n) := by
  classical
  exact S.filter fun g => match g with
    | r _ => !side
    | sr _ => side

/-- The selected exponents lie among m consecutive terms of a progression of invertible step. -/
def inUnitProgression {n : ℕ} (S : Finset (DihedralGroup n)) (side : Bool) (m : ℕ) : Prop :=
  ∃ start : ZMod n, ∃ step : (ZMod n)ˣ, ∀ g ∈ selected S side,
    ∃ k : Fin m, g = if side then sr (start + (k.val : ZMod n)*(step : ZMod n))
                           else r (start + (k.val : ZMod n)*(step : ZMod n))

/-- The number of holes in an enclosing progression obeys the stated square-root bound for every integer p ≥ 11. -/
def Uniform : Prop :=
  ∀ (p m : ℕ) (S : Finset (DihedralGroup (p*p))) (side : Bool),
    11≤p → S.card=2*p+1 → quotientsCover S → inUnitProgression S side m →
    p ≤ 4*(m-(selected S side).card)+3*p.sqrt+7

/-- Equivalent asymptotic form with explicit quantification and threshold. -/
def Asymptotic : Prop :=
  ∀ (p m t : ℕ) (S : Finset (DihedralGroup (p*p))) (side : Bool),
    11≤p → 1≤t → 36*t^2≤p → S.card=2*p+1 → quotientsCover S → inUnitProgression S side m →
    t*p ≤ 4*t*(m-(selected S side).card)+p

/-- Six possible component sizes and the corresponding necessary lower bounds on progression length. -/
def Cases (a m : ℕ) : Prop :=
  (a=9 ∧ 11≤m) ∨ (a=10 ∧ 12≤m) ∨ (a=11 ∧ 13≤m) ∨
  (a=12 ∧ 15≤m) ∨ (a=13 ∧ 18≤m) ∨ (a=14 ∧ 25≤m)

/-- Every enclosing progression of either component of a basis of size 23 satisfies the six-case bound. -/
def Order242 : Prop :=
  ∀ (m : ℕ) (S : Finset (DihedralGroup 121)) (side : Bool),
    S.card=23 → quotientsCover S → inUnitProgression S side m → Cases (selected S side).card m

end SpanSpec014

/-- The order-242 lower bound, inherited from the prime-square theorem. -/
theorem Dihedral014Comparator.physical_lower : Spec014.lower :=
  by sorry

/-- An explicit upper bound at order 242. -/
theorem Dihedral014Comparator.physical_upper : Spec014.upper :=
  by sorry

/-- Theorem 1, unrestricted interval. -/
theorem Dihedral014Comparator.physical_interval : Spec014.interval :=
  by sorry

/-- The reduction from a physical rotation coset to a normalized list of reflection exponents. -/
theorem Dihedral014Comparator.physical_subgroup_normalization : Spec014.subgroupBridge :=
  by sorry

/-- Theorem 2, uniform finite bound on progression holes. -/
theorem Dihedral014Comparator.uniform_physical_progression_span : SpanSpec014.Uniform :=
  by sorry

/-- Theorem 2, explicit threshold for the asymptotic bound. -/
theorem Dihedral014Comparator.asymptotic_physical_progression_span : SpanSpec014.Asymptotic :=
  by sorry

/-- Theorem 3, all six order-242 component bounds. -/
theorem Dihedral014Comparator.order_242_physical_progression_spans : SpanSpec014.Order242 :=
  by sorry

/-- The finite difference obstruction for every choice of nine digits. -/
theorem Dihedral014Comparator.normalized_grid_exclusion : Spec014.normalizedFailure :=
  by sorry

/-- A physical basis of size 23 cannot have a full rotation coset as its rotation component. -/
theorem Dihedral014Comparator.physical_coset_exclusion : Spec014.subgroupConclusion :=
  by sorry

/-- Theorem 1, exact minimum in the rotation-coset class. -/
theorem Dihedral014Comparator.exact_coset_minimum : CosetSpec014.minimum :=
  by sorry
