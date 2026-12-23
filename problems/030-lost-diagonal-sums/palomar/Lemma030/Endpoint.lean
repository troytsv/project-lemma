module

public import Lemma030.SmallLoss

@[expose] public section

/-! The endpoint, with no ordering or distinctness hypothesis on the summands.
The larger size allowance for at least six elements uses the equality theorem. -/

namespace Reflection
open Finset
variable {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}

theorem endpoint (hn : 3 ≤ B.card) (hk : A.card + 2*B.card ≤ p+1)
    (ht : (restricted A B).card ≤ A.card + B.card - 2) :
    (sums A B).card + 2 ≤ p := by
  by_contra! hs
  have h := narrow hn hk ht hs
  have hl := card_le_card h.sub
  have hp : 11 ≤ p := by
    by_contra! he
    have hh := Fact.out (p := p.Prime)
    have : 8 ≤ p := by omega
    interval_cases p <;> exact absurd hh (by decide)
  by_cases h3 : B.card = 3
  · exact narrow_three h hp h3
  by_cases h4 : B.card = 4
  · exact narrow_four h h4
  exact hs.not_ge (top (by omega) hk ht)

theorem equal (hn : 3 ≤ B.card) (hp : p = 3*B.card-1)
    (ht : (restricted B B).card ≤ 2*B.card-2) :
    (sums B B).card + 2 ≤ p := endpoint hn (by omega) (by omega)

private lemma full19 : (sums (upper 19) (upper 19)).card = 19 ∧
    (sums (seed 19) (upper 19)).card = 19 ∧
    (sums (upper 19) (seed 19)).card = 19 := by decide +kernel

lemma no_missing (he : 5 ≤ loss A B) (hk : (A ∪ B).card + 2*loss A B = p) :
    (sums A B).card = p := by
  obtain ⟨rfl,a,u,hu,h⟩ := (pair_equality he).mp hk
  rw [← copy_card _ (a+a) hu,← copy_sums]
  rcases h with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;> rw [x,y]
  · exact full19.2.1
  · exact full19.2.2
  · exact full19.1

theorem extended (hn : 6 ≤ B.card) (hk : A.card + 2*B.card ≤ p+2)
    (ht : (restricted A B).card ≤ A.card + B.card - 2) :
    (sums A B).card + 2 ≤ p := by
  by_contra! hs
  have he : 5 ≤ loss A B := by unfold loss; omega
  have hi := arbitrary_pair he
  have := card_le_card (show A ⊆ A ∪ B from subset_union_left)
  have hh := no_missing he (by unfold loss at *; omega)
  unfold loss at hi
  omega

theorem linear (A B : Finset (ZMod p)) : (A ∪ B).card + 3*loss A B ≤ p+11 := by
  have hp := p_card (A ∪ B)
  by_cases he : 4 ≤ loss A B
  · have h := pair_strict he
    have hs : loss A B - 1 + 1 = loss A B := by omega
    have hn : p - (A ∪ B).card + (A ∪ B).card = p := by omega
    by_contra! hh
    have hd : p - (A ∪ B).card + 12 ≤ 3*loss A B := by omega
    nlinarith
  · omega

theorem wide (hn : 3 ≤ B.card) (hk : 2*A.card + 3*B.card + 9 ≤ 2*p)
    (ht : (restricted A B).card ≤ A.card + B.card - 2) :
    (sums A B).card + 2 ≤ p := by
  have h := linear A B
  have := card_le_card (show A ⊆ A ∪ B from subset_union_left)
  unfold loss at h
  omega

end Reflection
