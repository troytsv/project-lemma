import WatsonClient
import WatsonTensor
import WatsonOdd
import WatsonAllowed
import WatsonFifth

/- The product, read in the reverse direction, and the comparison
   conditional on the two small ranks quoted in the paper. -/
namespace WatsonResults
open WatsonRect
set_option autoImplicit false

private theorem vanish {m : Nat} (f : Fin m → Nat) (s : List (Fin m))
    (h : (s.map f).sum = 0) : ∀ j ∈ s, f j = 0 := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.map_cons, List.sum_cons] at h
    intro j hj
    rcases List.mem_cons.mp hj with eq | mem
    · subst j
      omega
    · exact ih (by omega) j mem

private theorem uniqueUnit {m : Nat} (f : Fin m → Nat) (s : List (Fin m))
    (h : (s.map f).sum = 1) :
    ∃ i ∈ s, f i = 1 ∧ ∀ j ∈ s, f j = 1 → j = i := by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    rw [List.map_cons, List.sum_cons] at h
    by_cases ha : f a = 0
    · obtain ⟨i, mem, hi, unique⟩ := ih (by omega)
      refine ⟨i, List.mem_cons.mpr (.inr mem), hi, ?_⟩
      intro j hj hj'
      rcases List.mem_cons.mp hj with eq | hy
      · subst j
        omega
      · exact unique j hy hj'
    · refine ⟨a, List.mem_cons.mpr (.inl rfl), by omega, ?_⟩
      intro j hj hj'
      rcases List.mem_cons.mp hj with eq | hy
      · exact eq
      · have hz := vanish f s (by omega) j hy
        omega

private theorem hit : ∀ u v : Bool, u.toNat * v.toNat = 1 ↔ u = true ∧ v = true := by
  decide +kernel

theorem fromFactors {k m : Nat} (parts : Factors k m) : Partition k m := by
  obtain ⟨A, B, h⟩ := parts
  refine ⟨fun x j => A x j = true, fun j y => B j y = true, ?_, ?_⟩
  · intro x y j ha hb i
    apply (binary (x i) (y i)).resolve_left
    intro zero
    have hz := (h x y).trans (List.prod_eq_zero_iff_exists_zero_nat.mpr
      ⟨M (x i) (y i), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, zero⟩)
    have h0 := vanish _ _ hz j (List.mem_finRange j)
    have h1 := (hit (A x j) (B j y)).mpr ⟨ha, hb⟩
    exact Nat.zero_ne_one (h0.symm.trans h1)
  · intro x y lit
    have allOnes : (fun i => M (x i) (y i)) = (fun _ => 1) := funext lit
    have hx := h x y
    rw [allOnes, List.map_const', List.prod_replicate_nat, Nat.one_pow] at hx
    obtain ⟨i, _, hi, unique⟩ := uniqueUnit _ _ hx
    obtain ⟨left, right⟩ := (hit (A x i) (B i y)).mp hi
    exact ⟨i, left, right, fun j a b =>
      unique j (List.mem_finRange j) ((hit _ _).mpr ⟨a, b⟩)⟩

theorem equivalence (k m : Nat) : Partition k m ↔ Factors k m :=
  ⟨Partition.factors, fromFactors⟩

theorem counts :
    (5^4 - 4 * 4^3 = 369) ∧ (369 + (4^4 - 16) = 609) ∧
    (369 + (4^4 - 8) = 617) ∧ (361 + 248 = 609) ∧
    (5^5 - 4^5 - 5 * 4^4 = 821) ∧ (821 - 256 = 565) ∧
    (5^5 + 4^5 - (2^5 + 5 * 4^4) = 2837) ∧
    (1008 + 1008 + 240 + 565 = 2821) ∧ (2821 < 2837) := by
  decide +kernel

-- Both small lower bounds are hypotheses. This does not test the cube.
theorem first_failure (one : ∀ m, Partition 1 m → 5 ≤ m)
    (two : ∀ m, Partition 2 m → 25 ≤ m) :
    ∃ k, (k = 3 ∨ k = 4) ∧ (∃ m, Partition k m ∧ m < 5^k) ∧
      ∀ j, 1 ≤ j → j < k → ∀ m, Partition j m → 5^j ≤ m := by
  classical
  by_cases cube : ∃ m, Partition 3 m ∧ m < 5^3
  · refine ⟨3, .inl rfl, cube, ?_⟩
    intro j lo hi m p
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
    · exact one m p
    · exact two m p
  · refine ⟨4, .inr rfl, ⟨609, fourth, by decide +kernel⟩, ?_⟩
    intro j lo hi m p
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
    · exact one m p
    · exact two m p
    · exact Nat.le_of_not_gt (fun h => cube ⟨m, p, h⟩)

end WatsonResults
