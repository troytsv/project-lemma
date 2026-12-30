import EOCharge

namespace CriticalJoin.Terminal
open Finset RealPrice Restrict Restrict.Common Greedy
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W U S : Finset α} {x : ι → ℝ}

private theorem tooHigh {q y : ℝ} {k d : ℕ} (low : 0 ≤ q)
    (high : q < 21 * (k : ℝ) - 19 * (d : ℝ) / 4 - y)
    (charge : 21 * (k : ℝ) - 19 * (d : ℝ) / 4 ≤ y) : False := by
  linarith only [low, high, charge]

/-- Only the strict deletion estimates and the literal point bound are
needed besides the traces. No application of the cut theorem enters. -/
theorem Singleton.of_deletion (tr : Traces I F W x U) (del : Deletion I F W x U)
    (price : ∀ {a : α}, a ∈ U →
      69/4 ≤ cost ((active I F U).filter fun i => a ∈ F i) (orig F W) x) :
    ∀ S : Finset α, EndSide I F U S → S.card = 1 →
      ∀ i ∈ active I F S, (F i ∩ U).card ≠ 3 := by
  intro S side one i hi three
  obtain ⟨D, sub, two | four⟩ := Singleton.two_or_four tr price side one hi three
  · obtain ⟨size, bound, expensive⟩ := two
    obtain ⟨low, _, high⟩ := del D sub (card_pos.mp (by omega)) 1 bound
    apply tooHigh low high
    rw [size]
    exact le_trans (by norm_num) expensive
  · obtain ⟨size, bound, expensive⟩ := four
    obtain ⟨low, _, high⟩ := del D sub (card_pos.mp (by omega)) 2 bound
    apply tooHigh low high
    rw [size]
    exact le_trans (by norm_num) expensive

/-- An end side of size one cannot be incident to a current triple. -/
theorem Failure.no_singleton_triple (h : Failure I F W x U)
    (price : ∀ {a : α}, a ∈ U →
      69/4 ≤ cost ((active I F U).filter fun i => a ∈ F i) (orig F W) x) :
    ∀ S : Finset α, EndSide I F U S → S.card = 1 →
      ∀ i ∈ active I F S, (F i ∩ U).card ≠ 3 :=
  Singleton.of_deletion h.traces h.deletion price

end CriticalJoin.Terminal
