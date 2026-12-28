module

public import Lemma040.C16Realize

@[expose] public section

namespace Capacity16
set_option autoImplicit false

def fit (k v : Nat) (types xs : List Nat) : Bool :=
  xs.length == v && xs.all (fun m => types.contains m) &&
    (List.range 16).all (fun j => decide (visits xs j ≤ k))

def clash (types : List Nat) : Bool :=
  types.all fun a => types.all fun b =>
    (List.range 16).any fun j => a.testBit j && b.testBit j

private theorem fit_iff {k v : Nat} {types xs : List Nat} :
    fit k v types xs = true ↔
      (xs.length = v ∧ ∀ m ∈ xs, m ∈ types) ∧ ∀ j < 16, visits xs j ≤ k := by
  simp only [fit, Bool.and_eq_true_iff, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, List.mem_range, decide_eq_true_eq]

theorem certified {k v : Nat} {types xs : List Nat}
    (cross : clash types = true) (ok : fit k v types xs = true) :
    ∃ B : Board v, Cover k B := by
  obtain ⟨⟨len, inside⟩, bounded⟩ := fit_iff.mp ok
  refine realize xs len (fun j => bounded j.val j.isLt) ?_
  intro a ha b hb
  simp only [clash, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.and_eq_true_iff] at cross
  obtain ⟨j, hj, both⟩ := cross a (inside a ha) b (inside b hb)
  exact ⟨⟨j, hj⟩, both⟩

theorem fit_append {k v l w : Nat} {types xs ys : List Nat}
    (a : fit k v types xs = true) (b : fit l w types ys = true) :
    fit (k+l) (v+w) types (xs ++ ys) = true := by
  obtain ⟨⟨hx, ix⟩, bx⟩ := fit_iff.mp a
  obtain ⟨⟨hy, iy⟩, bys⟩ := fit_iff.mp b
  refine fit_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩
  · rw [List.length_append, hx, hy]
  · intro m hm
    exact (List.mem_append.mp hm).elim (ix m) (iy m)
  · intro j hj
    simpa only [visits, List.filter_append, List.length_append] using
      Nat.add_le_add (bx j hj) (bys j hj)

end Capacity16
