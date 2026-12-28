module

public import Lemma040.MDCone

@[expose] public section

namespace Cov.MinDual
set_option autoImplicit false

/-- The coverage test reads only the low mask of an image word. Its target
    index can be checked independently against the desired list of families. -/
theorem route {p h : Nat} {A cuts images : List Nat}
    (all : Cone.complete A cuts images = true) (ok : cuts.all (cut p h A) = true)
    (x : Nat) (good : Good A x) :
    (∃ d u, Cert p h (x :: A) d u) ∨ ∃ n ∈ images, Pack.low n = x := by
  have hx : (layer 16 4).testBit x = true := by
    rw [← good.1.2]
    exact layer_hit good.1.1
  have eq := congrArg (fun y : Nat => y.testBit x) (eq_of_beq all)
  change (layer 16 4 &&& (excluded A ||| (Cone.region A cuts |||
    marks (images.map Pack.low)))).testBit x = (layer 16 4).testBit x at eq
  simp only [Nat.testBit_and, Nat.testBit_or, excluded_spec good, hx, Bool.true_and,
    Bool.false_or, Bool.or_eq_true] at eq
  rcases eq with hit | marked
  · exact Or.inl (covered good ok hit)
  exact Or.inr (List.mem_map.mp (marks_hit marked))

theorem mapped {p h : Nat} {A cuts images : List Nat} {B : List (List Nat)}
    (all : Cone.complete A cuts images = true) (ok : cuts.all (cut p h A) = true)
    (links : images.all (Pack.link A B) = true) (x : Nat) (good : Good A x) :
    (∃ d u, Cert p h (x :: A) d u) ∨ ∃ T ∈ B, Renamed (x :: A) T := by
  rcases route all ok x good with cert | ⟨n, hn, rfl⟩
  · exact Or.inl cert
  exact Or.inr (Pack.linked (List.all_eq_true.mp links n hn))

end Cov.MinDual
