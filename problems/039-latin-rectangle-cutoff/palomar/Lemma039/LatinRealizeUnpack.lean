module

public import Lemma039.LatinRealizeDarts
public import Lemma039.Population

@[expose] public section

open Finset LatinPhase

namespace LatinRealize

theorem enum_sum {A : Type*} {s : Finset A} {n : ℕ} (e : Fin n ≃ ↥s) (f : A → ℝ) :
    (∑ x, f (e x)) = ∑ a ∈ s, f a := by
  refine sum_bij (fun x _ => (e x).val) (fun x _ => (e x).property) ?_ ?_ (fun _ _ => rfl)
  · exact fun _ _ _ _ h => e.injective (Subtype.ext h)
  · intro a ha
    exact ⟨e.symm ⟨a, ha⟩, mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)⟩

theorem row_mass {E : Type*} [Fintype E] [DecidableEq E] {m p n : ℕ}
    [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)}
    (z : E → H m) (g : E → ℝ → ℝ) (q : H m × ZMod p)
    (e : Fin n ≃ ↥(symbols E T)) (x : Fin n) :
    mass (fun y => rowKey z g q (e y)) x = (n : ℝ) * rowMid T z g q (e x) := by
  have hc : (symbols E T).card = n := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr e).symm
  have hn : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le x.val) x.isLt))
  rw [mass, rowMid, enum_sum e (fun v => credit (rowKey z g q v) (rowKey z g q (e x))),
    hc, mul_comm (n : ℝ), div_mul_cancel₀ _ hn]

theorem pair_sum {A : Type*} [DecidableEq A] {s : Finset A} {n : ℕ}
    (e : Fin n ≃ ↥s) (f : A → A → ℝ) (h : ∀ x, f x x = 0) :
    (∑ b ∈ darts n, f (e b.1) (e b.2)) = ∑ x ∈ s, ∑ y ∈ s, f x y := by
  refine (darts_sum (fun x y => f (e x) (e y))).trans ?_
  refine Eq.trans ?_ (enum_sum e (fun x => ∑ y ∈ s, f x y))
  refine sum_congr rfl fun x _ => Eq.trans ?_ (enum_sum e (f (e x)))
  refine sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · subst y
    simp [h]
  · simp [hxy]

end LatinRealize
