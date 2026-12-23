module

public import Lemma030.SmallBounds
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
A nonempty set of nonzero residues stable under multiplication by a
scalar has size a multiple of the scalar's order. We use the product
directly, so there is no need to compute multiplicative orders.
-/

namespace Reflection
open Finset
variable {p : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}

lemma p_card (B : Finset (ZMod p)) : B.card ≤ p := by
  simpa only [ZMod.card] using B.card_le_univ

lemma nz {i : ℕ} (hi : 0 < i) (hp : i < p) : (i : ZMod p) ≠ 0 :=
  fun h => not_le.mpr hp (Nat.le_of_dvd hi ((ZMod.natCast_eq_zero_iff i p).mp h))

lemma double_prime (hp : 2 < p) : Double (ZMod p) := by
  intro a b he
  have hn := nz (by decide : 0 < 2) hp
  apply mul_left_cancel₀ hn
  simpa only [Nat.cast_ofNat, two_mul] using he

lemma triple_prime (hp : 3 < p) : Triple (ZMod p) := by
  intro a b he
  have hn := nz (by decide : 0 < 3) hp
  apply mul_left_cancel₀ hn
  change a+a+a = b+b+b at he
  rw [Nat.cast_ofNat, show (3 : ZMod p)*a = a+a+a by ring, he]
  ring

lemma stable_product (S : Finset (ZMod p)) (j : ℕ) (hj : 1 ≤ j) (hj' : j < p)
    (h0 : ∀ d ∈ S, d ≠ 0) (hs : ∀ d ∈ S, j*d ∈ S) : p ∣ j^S.card-1 := by
  have hne := nz hj hj'
  have hi : Function.Injective (fun d : ZMod p => j*d) :=
    fun _ _ he => mul_left_cancel₀ hne he
  have him : S.image (fun d : ZMod p => j*d) = S := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr hs)
    rw [card_image_of_injective _ hi]
  have hp : (j : ZMod p)^S.card * ∏ d ∈ S, d = ∏ d ∈ S, d := by
    calc
      _ = ∏ d ∈ S, (j : ZMod p)*d := by rw [prod_mul_distrib, prod_const]
      _ = ∏ d ∈ S.image (fun d : ZMod p => j*d), d := by rw [prod_image hi.injOn]
      _ = _ := by rw [him]
  have hp' : (j : ZMod p)^S.card = 1 := by
    apply mul_right_cancel₀ (prod_ne_zero_iff.mpr h0 : (∏ d ∈ S, d) ≠ 0)
    rw [one_mul,hp]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hj), Nat.cast_pow, Nat.cast_one, hp', sub_self]

end Reflection
