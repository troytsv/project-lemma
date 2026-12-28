module

public import Lemma040.HSIncidence
public import Lemma040.HSLevel

@[expose] public section

namespace Cov.HighSuffix
set_option autoImplicit false

private theorem sum_rates {A u : List Nat} (len : A.length = u.length)
    (h : Question.legal A) (B : List Nat) (inside : ∀ a ∈ B, a ∈ A) :
    (B.map (value (rates A u))).sum = B.length * u.sum + (B.map (column A u)).sum := by
  induction B with
  | nil => simp
  | cons a B ih =>
    have ht : ∀ b ∈ B, b ∈ A := fun b hb => inside b (.tail _ hb)
    have hits : ∀ b ∈ A, Meets a b := h.2.2 a (inside a (.head _))
    rw [List.map_cons, List.sum_cons, rate_at len hits, ih ht, List.length_cons,
      Nat.succ_mul, List.map_cons, List.sum_cons]
    omega

/-- A dual bill already gives the same finite inequalities as a price leaf.
    Every mask meeting all rows receives the base, including unlisted fours. -/
theorem asPrice {A : List Nat} {d : Nat} {u : List Nat}
    (legal : Question.legal A) (h : MinDual.Cert 11 1968 A d u) :
    Literal A (rates A u) u.sum d := by
  obtain ⟨_,len,cost,rows,total⟩ := h
  refine ⟨rate_len A u, ?_, ?_, ?_, ?_⟩
  · intro x _ _ hits
    rw [rate_at len hits]
    exact Nat.le_add_right _ _
  · intro x hx
    rw [rate_at len (x := x) (legal.2.2 x hx)]
    exact Nat.add_le_add_left (rows x hx) _
  · rw [sum_rates len legal A (fun _ hx => hx)]
    exact Nat.add_le_add_left total _
  · rw [rate_sum len legal.2.1]
    omega

end Cov.HighSuffix
