module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

namespace SpanSpec014

open DihedralGroup

def quotientsCover {n : ℕ} (S : Finset (DihedralGroup n)) : Prop :=
  ∀ g, ∃ x ∈ S, ∃ y ∈ S, x*y⁻¹=g

/-- False selects rotations and true selects reflections. The returned objects
    are the original group elements of S, rather than signed exponents. -/
noncomputable def selected {n : ℕ} (S : Finset (DihedralGroup n)) (side : Bool) : Finset (DihedralGroup n) := by
  classical
  exact S.filter fun g => match g with
    | r _ => !side
    | sr _ => side

def inUnitProgression {n : ℕ} (S : Finset (DihedralGroup n)) (side : Bool) (m : ℕ) : Prop :=
  ∃ start : ZMod n, ∃ step : (ZMod n)ˣ, ∀ g ∈ selected S side,
    ∃ k : Fin m, g = if side then sr (start + (k.val : ZMod n)*(step : ZMod n))
                           else r (start + (k.val : ZMod n)*(step : ZMod n))

def Uniform : Prop :=
  ∀ (p m : ℕ) (S : Finset (DihedralGroup (p*p))) (side : Bool),
    11≤p → S.card=2*p+1 → quotientsCover S → inUnitProgression S side m →
    p ≤ 4*(m-(selected S side).card)+3*p.sqrt+7

/-- Equivalent asymptotic form with explicit quantification and threshold. -/
def Asymptotic : Prop :=
  ∀ (p m t : ℕ) (S : Finset (DihedralGroup (p*p))) (side : Bool),
    11≤p → 1≤t → 36*t^2≤p → S.card=2*p+1 → quotientsCover S → inUnitProgression S side m →
    t*p ≤ 4*t*(m-(selected S side).card)+p

def Cases (a m : ℕ) : Prop :=
  (a=9 ∧ 11≤m) ∨ (a=10 ∧ 12≤m) ∨ (a=11 ∧ 13≤m) ∨
  (a=12 ∧ 15≤m) ∨ (a=13 ∧ 18≤m) ∨ (a=14 ∧ 25≤m)

def Order242 : Prop :=
  ∀ (m : ℕ) (S : Finset (DihedralGroup 121)) (side : Bool),
    S.card=23 → quotientsCover S → inUnitProgression S side m → Cases (selected S side).card m

end SpanSpec014
