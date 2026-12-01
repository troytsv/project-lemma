import Specification
import Critical
import IntegerExpansion
import Rectify

namespace SparseCritical

private theorem free {G : Type*} [AddCommGroup G] {S : Finset G}
    (h : SparseSpec.progressionFree S) : APFree S := by
  intro a ha b hb c hc eqn
  have hb' : a+(b-a)=b := by abel
  have hc' : a+(b-a)+(b-a)=c := by
    calc a+(b-a)+(b-a) = (b+b)-a := by abel
         _ = (a+c)-a := by rw [eqn]
         _ = c := by abel
  have hh := h a ha (b-a) (hb'.symm ▸ hb) (hc'.symm ▸ hc)
  exact (sub_eq_zero.mp hh).symm

private theorem reflected_eq {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) :
    SparseSpec.reflected S = fullReflections S := by
  ext z
  simp [SparseSpec.reflected, fullReflections]
  grind

theorem integer_reflection_expansion : SparseSpec.integerExpansion := by
  intro X hn hf
  rw [reflected_eq]
  exact integer_expansion X hn (free hf)

private theorem finite_bound {p : ℕ} [Fact p.Prime] (B : Finset (ZMod p))
    (hn : 5 ≤ B.card) (hs : 6^(B.card-1)<p) (hf : APFree B) :
    3*B.card ≤ (fullReflections B).card := by
  obtain ⟨X,hX,hA,hR⟩ := lift_reflections B (Finset.card_pos.mp (by omega)) hs hf
  have lower := integer_expansion X (by omega) hA
  omega

theorem prime_reflection_expansion : SparseSpec.modularExpansion := by
  intro p _ B hn hs hf
  rw [reflected_eq]
  exact finite_bound B hn hs (free hf)

theorem excluded_top_endpoint : SparseSpec.excludedEndpoint := by
  intro p _ A B hl hs hr hc ht
  have ordinary : SparseSpec.sums A B = ordinarySum A B := by
    ext z
    simp [SparseSpec.sums,ordinarySum]
    grind
  have restricted : SparseSpec.restricted A B = restrictedSum A B := by
    ext z
    simp [SparseSpec.restricted,restrictedSum]
    grind
  rw [ordinary] at ht
  rw [restricted] at hc
  obtain ⟨hfree,hupper⟩ := top_structure A B hl hc hr ht
  exact (Nat.not_lt_of_ge (finite_bound B hl hs hfree)) hupper

end SparseCritical
