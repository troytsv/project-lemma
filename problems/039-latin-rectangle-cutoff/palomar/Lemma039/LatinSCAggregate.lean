module

public import Lemma039.LatinSCCharges

@[expose] public section

open Finset LatinPhase LatinBetween
noncomputable section
namespace LatinStrict

variable {E : Type*} [Fintype E] [Nonempty E] {m p n k : ℕ}
  [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)} {z : E → H m}

/-- All y including x, for a fixed first label and primitive row. -/
theorem fixed_sq (cap : Sizes E m p) (hT : Transversal T) (hz : thin z)
    {b : H m} (hb : b ∈ L m) {x : ZMod p} (hx : x ∈ T) (τ : E → E) (a : E) :
    (m:ℝ)*p*(∑ c : E, ∑ y ∈ T, (charge T τ a c (dot b (z a)) (dot b (z c)) x y)^2)
      ≤ 2^32*(Fintype.card E:ℝ)*T.card^3 := by
  have hp := cap.prime_size
  have h5 : 5 ≤ p := by omega
  have q : 2*(p:ℝ) ≤ 5*T.card := by
    have h : (5:ℝ) ≤ p := by exact_mod_cast h5
    have e := hT.real_card
    unfold width at e
    linarith only [e,h]
  refine le_trans ?_ (final_price (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) q cap.primitive cap.thin_rate cap.local_rate)
  refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun c _ =>
    charge_sq h5 cap.fits hT hx τ a c (dot b (z a)) (dot b (z c))) ?_) (by positivity)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (collisions hz hb a) (by positivity))

def bill (T : Finset (ZMod p)) (τ : E → E) (z : E → H m)
    (b : H m) (U V : E × ZMod p) :=
  charge T τ U.1 V.1 (dot b (z U.1)) (dot b (z V.1)) U.2 V.2

theorem physical_sq (cap : Sizes E m p) (hT : Transversal T) (hz : thin z)
    {b : H m} (hb : b ∈ L m) (τ : E → E) :
    (m:ℝ)*p*(∑ U ∈ symbols E T, ∑ V ∈ symbols E T, (bill T τ z b U V)^2)
      ≤ 2^32*((symbols E T).card:ℝ)^2 * (T.card:ℝ)^2 := by
  have fixed (U : E × ZMod p) (hU : U ∈ symbols E T) :
      (m:ℝ)*p*(∑ V ∈ symbols E T, (bill T τ z b U V)^2)
        ≤ 2^32*(Fintype.card E:ℝ)*T.card^3 := by
    rw [symbols,sum_product]
    exact fixed_sq cap hT hz hb (mem_product.mp hU).2 τ U.1
  rw [mul_sum]
  refine (sum_le_sum fixed).trans_eq ?_
  rw [sum_const,nsmul_eq_mul, symbol_count, Nat.cast_mul]
  ring

theorem sum_read {A : Type*} {s : Finset A} (e : Fin n ≃ ↥s) (f : A → ℝ) :
    (∑ i, f (e i).val) = ∑ a ∈ s, f a := by
  exact (Equiv.sum_comp e (fun x => f x.val)).trans (sum_attach s f)

theorem card_read {A : Type*} {s : Finset A} (e : Fin n ≃ ↥s) :
    s.card = n := by simpa using (Fintype.card_congr e).symm

theorem read_sq (cap : Sizes E m p) (hT : Transversal T) (hz : thin z)
    {b : H m} (hb : b ∈ L m) (τ : E → E) (c : Fin n ≃ ↥(symbols E T)) :
    (m:ℝ)*p*(∑ w, ∑ u, (bill T τ z b (c u).val (c w).val)^2)
      ≤ 2^32*(n:ℝ)^2*(T.card:ℝ)^2 := by
  have h := physical_sq cap hT hz hb τ
  rw [card_read c] at h
  rw [sum_comm]
  refine le_trans (le_of_eq ?_) h
  congr 1
  calc
    _ = ∑ u, ∑ V ∈ symbols E T, (bill T τ z b (c u).val V)^2 :=
      sum_congr rfl fun _ _ => sum_read c _
    _ = _ := sum_read c (fun U => ∑ V ∈ symbols E T, (bill T τ z b U V)^2)

end LatinStrict
end
