import WatsonRect

/- Row-mask client. Read the five printed row words as little-endian masks.
   This specification has no dependence on the internal edge and label encodings. -/
namespace WatsonClient

set_option autoImplicit false

def printed (r : Fin 5) (e : Fin 6) : Nat :=
  let mask : Nat := match r.val with
    | 0 => 7 | 1 => 25 | 2 => 42 | 3 => 52 | _ => 63
  mask / (2^e.val) % 2

theorem all_entries : WatsonRect.M = printed := by
  have table : ∀ r e, WatsonRect.M r e = printed r e := by decide +kernel
  exact funext (fun r => funext (table r))

def ProductClaim (k m : Nat) : Prop :=
  ∃ (A : (Fin k → Fin 5) → Fin m → Bool) (B : Fin m → (Fin k → Fin 6) → Bool),
    ∀ (r : Fin k → Fin 5) (e : Fin k → Fin 6),
      ((List.finRange m).map (fun j => (A r j).toNat * (B j e).toNat)).sum =
      ((List.finRange k).map (fun i => printed (r i) (e i))).prod

theorem fourth : ProductClaim 4 609 := by
  unfold ProductClaim
  rw [← all_entries]
  exact WatsonRect.fourth_factors

theorem higher (k : Nat) (hk : 4 ≤ k) :
    ProductClaim k (609 * 5^(k - 4)) ∧ 609 * 5^(k - 4) < 5^k := by
  unfold ProductClaim
  rw [← all_entries]
  exact WatsonRect.factors_from_four k hk

-- A simultaneous reordering is harmless. Reversing only the column can flip a bit.
private def row (i : Fin 4) : Fin 5 :=
  match i.val with
  | 0 => 1 | 1 => 2 | 2 => 3 | _ => 1

private def asc (i : Fin 4) : Fin 6 := ⟨i.val, by omega⟩
private def desc (i : Fin 4) : Fin 6 := ⟨3 - i.val, by omega⟩

theorem reversal :
    WatsonRect.Lit row asc ∧ ¬ WatsonRect.Lit row desc := by
  unfold WatsonRect.Lit
  decide +kernel

-- The first two widths and the rejected left neighbor of the strict range.
theorem boundary :
    (609 * 5^0 < 5^4) ∧ (609 * 5^1 = 3045) ∧ (3045 < 5^5) ∧
    ¬ (609 * 5^((3 : Nat) - 4) < 5^3) := by decide +kernel

end WatsonClient
