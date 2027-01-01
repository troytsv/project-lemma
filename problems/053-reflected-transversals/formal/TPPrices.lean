import TPCount
import TPThree

namespace CriticalJoin.Greedy
open Finset Restrict RealPrice
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
  {I : Finset ι} {F : ι → Finset α} {W : Finset α} {x : ι → ℝ} {U : Finset α}

theorem Traces.odd_no_triple (h : Traces I F W x U) (odd : Odd U.card)
    (nt : ∀ i ∈ active I F U, (F i ∩ U).card ≤ 2) :
    21/2 ≤ cost (active I F U) (orig F W) x - 23 * (U.card : ℝ) / 4 := by
  obtain ⟨k, hk⟩ := odd
  have cases : U.card = 1 ∨ U.card = 3 ∨ 5 ≤ U.card := by omega
  rcases cases with c | c | c
  · have one := h.by_max_size 1 (fun i _ =>
      (card_le_card (inter_subset_right : F i ∩ U ⊆ U)).trans c.le)
    rw [Nat.cast_one] at one
    have u : (U.card : ℝ) = 1 := by exact_mod_cast c
    have small (p t : ℝ) (e : t = 1) (lo : 69/4 * t ≤ 1 * p) :
        21/2 ≤ p - 23 * t / 4 := by linarith only [e, lo]
    exact small _ _ u one
  · have u : (U.card : ℝ) = 3 := by exact_mod_cast c
    have middle (p t : ℝ) (e : t = 3) (lo : 111/4 ≤ p) :
        21/2 ≤ p - 23 * t / 4 := by linarith only [e, lo]
    exact middle _ _ u (h.three_price c nt)
  · have two := h.by_max_size 2 nt
    rw [Nat.cast_ofNat] at two
    have u : (5 : ℝ) ≤ U.card := by exact_mod_cast c
    have large (p t : ℝ) (e : 5 ≤ t) (lo : 69/4 * t ≤ 2 * p) :
        21/2 ≤ p - 23 * t / 4 := by linarith only [e, lo]
    exact large _ _ u two

end CriticalJoin.Greedy
