module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-- For e ≥ 5, |A ∪ B| + 2e ≤ p. Equality requires p = 19 and, up to a common invertible affine map and exchange, (A, B) = (S, V) or (V, V), where S = {0, 1, 3, 12, 14, 15} and V = S ∪ {17}. Both cases attain equality. -/
theorem Lemma030Comparator.sharp_loss :
  ∀ {p : ℕ} [Fact (Nat.Prime p)] {A B : Finset (ZMod p)},
  let s := ((A ×ˢ B).image fun q => q.1 + q.2);
  let t := (((A ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2);
  let e := s.card-t.card;
  let u := (A ∪ B).card;
  let S := ({0,1,3,12,14,15} : Finset (ZMod p));
  let V := insert 17 S;
  5 ≤ e → u + 2*e ≤ p ∧ (u + 2*e = p ↔ p = 19 ∧ ∃ a v : ZMod p, v ≠ 0 ∧ ((A.image (fun x => a+v*x) =
    S ∧ B.image (fun x => a+v*x) = V) ∨ (A.image (fun x => a+v*x) = V ∧ B.image (fun x => a+v*x) =
    S) ∨ (A.image (fun x => a+v*x) = V ∧ B.image (fun x => a+v*x) = V))) :=
  by sorry

/-- For a set B of at least five elements with no nonconstant three-term progression, at least 3|B| distinct values 2x − y occur on B × B. Equality holds precisely for affine copies of {0, 1, 3, 12, 14, 15} modulo 19. -/
theorem Lemma030Comparator.sharp_reflections :
  ∀ {p : ℕ} [Fact (Nat.Prime p)] {B : Finset (ZMod p)},
  let R := ((B ×ˢ B).image fun q => q.1 + q.1 - q.2);
  (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+z=y+y → x=y) → 5 ≤ B.card → 3*B.card ≤ R.card ∧ (R.card = 3*B.card ↔
    p = 19 ∧ (∃ a u : ZMod p, u ≠ 0 ∧ B.image (fun x => a+u*x) = ({0,1,3,12,14,15} : Finset (ZMod
    p)))) :=
  by sorry

/-- Whenever e ≥ 4, the strict inequality 3e(e − 1) < (e + 3)(p − |A ∪ B|) holds. -/
theorem Lemma030Comparator.strict_loss :
  ∀ {p : ℕ} [Fact (Nat.Prime p)] {A B : Finset (ZMod p)},
  let s := ((A ×ˢ B).image fun q => q.1 + q.2);
  let t := (((A ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1 + q.2);
  let e := s.card-t.card;
  let u := (A ∪ B).card;
  4 ≤ e → 3*(e*(e-1)) < (e+3)*(p-u) :=
  by sorry
