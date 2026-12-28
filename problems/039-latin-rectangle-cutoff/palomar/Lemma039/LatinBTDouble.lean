module

public import Lemma039.LatinBTGram

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

private def doubleCarry {m : ℕ} [NeZero m] (x : ZMod m) : Fin 2 :=
  ⟨(x.val + x.val) / m, by
    apply (Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr
    have hx := x.val_lt
    omega⟩

private theorem double_recover {m : ℕ} [NeZero m] {x y : ZMod m}
    (hc : doubleCarry x = doubleCarry y) (he : x+x = y+y) : x = y := by
  have hd : (x.val + x.val) / m = (y.val + y.val) / m := congrArg Fin.val hc
  have hr := congrArg ZMod.val he
  rw [ZMod.val_add, ZMod.val_add] at hr
  have h := Nat.mod_add_div (x.val + x.val) m
  rw [hr, hd, Nat.mod_add_div] at h
  apply ZMod.val_injective m
  omega

/-- Two carry bits suffice to recover the input, even for an even modulus. -/
theorem double_sum {m p : ℕ} [NeZero m] [Fact p.Prime] (hp : 2 < p)
    (f : G m p → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x : G m p, f (x+x)) ≤ 4 * ∑ x : G m p, f x := by
  let pack : G m p → (Fin 2 × Fin 2) × G m p :=
    fun x => ((doubleCarry x.1.1, doubleCarry x.1.2), x+x)
  have hi : Function.Injective pack := by
    intro x y h
    have hc : (doubleCarry x.1.1, doubleCarry x.1.2) =
        (doubleCarry y.1.1, doubleCarry y.1.2) := congrArg Prod.fst h
    have he : x+x = y+y := congrArg Prod.snd h
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact double_recover (congrArg Prod.fst hc) (congrArg (fun z : G m p => z.1.1) he)
    · exact double_recover (congrArg Prod.snd hc) (congrArg (fun z : G m p => z.1.2) he)
    · have h2 : (2 : ZMod p) ≠ 0 := by
        intro e
        rw [← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff] at e
        exact Nat.not_dvd_of_pos_of_lt (by decide) hp e
      apply mul_left_cancel₀ h2
      rw [two_mul, two_mul]
      exact congrArg Prod.snd he
  calc
    _ = ∑ z ∈ univ.image pack, f z.2 :=
      (sum_image (s := univ) (f := fun z : (Fin 2 × Fin 2) × G m p => f z.2) hi.injOn).symm
    _ ≤ ∑ z : (Fin 2 × Fin 2) × G m p, f z.2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => hf z.2)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change (∑ _ : Fin 2 × Fin 2, ∑ x : G m p, f x) = _
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      norm_num

end LatinBetween
end
