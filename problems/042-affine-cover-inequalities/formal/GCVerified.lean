import GCMain

/-! RealPrice supplies all scalar identities for (3). The last theorem
assumes only the separate trace estimate beyond the prepared input. -/
namespace CriticalJoin.Greedy
open Finset RealPrice Restrict
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W U : Finset α} {x : ι → ℝ} {i : ι}

theorem scalar_valid : Scalar :=
  fun _ _ v => ⟨rate_nonneg v, (basic v).1, fun hr => rate_identity hr v⟩

theorem ordered (hx : ExactLoad I F W x)
    (hv : ∀ i ∈ I, Valid (orig F W i) (x i)) (hn : I.card ≤ W.card) :
    ∃ T U, Outcome I F W x T U :=
  ordered_choice scalar_valid hx hv hn

theorem finish (hx : ExactLoad I F W x)
    (hv : ∀ i ∈ I, Valid (orig F W i) (x i)) (hn : I.card ≤ W.card)
    (trace : TraceInput I F W x) :
    21 * (rank I F W : ℝ) ≤ 20 * mass I x + 4 * (W.card : ℝ) :=
  cover_of_trace scalar_valid hx hv hn trace

end CriticalJoin.Greedy
