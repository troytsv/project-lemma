module

public import Lemma040.MDLower
public import Lemma040.MDRoute

@[expose] public section

namespace Cov.MinDual
set_option autoImplicit false

/-- A boolean certificate excludes even equality at the requested mass.
    z ≥ x ≥ 0 on the list. No order or strict positivity is used. -/
theorem sound {p h : Nat} {A : List Nat} {d : Nat} {u : List Nat}
    (ok : test p h A d u = true) (z : Nat → ℝ) (x : ℝ)
    (len : A.length ≤ p) (nonneg : 0 ≤ x) (floor : ∀ a ∈ A, x ≤ z a)
    (rows : ∀ a ∈ A, (A.map (fun b => (coeff a b : ℝ) * z b)).sum ≤ 21)
    (large : (h : ℝ) ≤ 40 * ((A.map z).sum + ((p - A.length : Nat) : ℝ) * x)) : False :=
  (not_lt_of_ge large) (reject ((test_matrix p h A d u).mp ok) z x len nonneg floor rows)

theorem cut_reject {p h : Nat} {A : List Nat} {word y : Nat}
    (ok : cut p h A word = true) (good : Good A y) (more : Cone.dominates A y (Pack.low word))
    (z : Nat → ℝ) (x : ℝ) (len : (y :: A).length ≤ p)
    (nonneg : 0 ≤ x) (floor : ∀ a ∈ (y :: A), x ≤ z a)
    (rows : ∀ a ∈ (y :: A), ((y :: A).map (fun b => (coeff a b : ℝ) * z b)).sum ≤ 21) :
    40 * (((y :: A).map z).sum + ((p - (y :: A).length : Nat) : ℝ) * x) < (h : ℝ) := by
  obtain ⟨diag,old⟩ := (cut_iff p h A word).mp ok
  exact reject ((cert_iff _ _ _ _ _).mp (reuse good diag more old)) z x len nonneg floor rows

/-- Extract the image word on the actual added mask. A separate index
    proof can interpret the remaining bits of the word. -/
theorem image {p h : Nat} {A cuts images : List Nat}
    (all : Cone.complete A cuts images = true) (ok : cuts.all (cut p h A) = true)
    (y : Nat) (good : Good A y) (z : Nat → ℝ) (x : ℝ) (len : (y :: A).length ≤ p)
    (nonneg : 0 ≤ x) (floor : ∀ a ∈ (y :: A), x ≤ z a)
    (rows : ∀ a ∈ (y :: A), ((y :: A).map (fun b => (coeff a b : ℝ) * z b)).sum ≤ 21)
    (large : (h : ℝ) ≤ 40 * (((y :: A).map z).sum + ((p - (y :: A).length : Nat) : ℝ) * x)) :
    ∃ n ∈ images, Pack.low n = y := by
  rcases route all ok y good with ⟨d,u,bill⟩ | found
  · exact False.elim (sound ((test_iff _ _ _ _ _).mpr bill) z x len nonneg floor rows large)
  exact found

/-- The common-minimum test, with the complete original packed renaming check. -/
theorem transport {p h : Nat} {A cuts images : List Nat} {B : List (List Nat)}
    (all : Cone.complete A cuts images = true) (ok : cuts.all (cut p h A) = true)
    (links : images.all (Pack.link A B) = true)
    (y : Nat) (good : Good A y) (z : Nat → ℝ) (x : ℝ) (len : (y :: A).length ≤ p)
    (nonneg : 0 ≤ x) (floor : ∀ a ∈ (y :: A), x ≤ z a)
    (rows : ∀ a ∈ (y :: A), ((y :: A).map (fun b => (coeff a b : ℝ) * z b)).sum ≤ 21)
    (large : (h : ℝ) ≤ 40 * (((y :: A).map z).sum + ((p - (y :: A).length : Nat) : ℝ) * x)) :
    ∃ T ∈ B, Renamed (y :: A) T := by
  rcases mapped all ok links y good with ⟨d,u,bill⟩ | found
  · exact False.elim (sound ((test_iff _ _ _ _ _).mpr bill) z x len nonneg floor rows large)
  exact found

end Cov.MinDual
