module

public import Lemma030.Four

@[expose] public section

/-! Exact small failures of the coefficient two, including all possible
centres and union sizes for at least three lost sums. -/

namespace Reflection
open Finset
variable {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}

lemma Similar.off_card (h : Similar B C) : (off B).card = (off C).card := by
  obtain ⟨a,u,hu,rfl⟩ := h
  rw [← copy_off _ _ hu,copy_card _ _ hu]

lemma triple_facts : (off (base 7)).card = 4 ∧ Free (base 7) := by decide +kernel

lemma three_cases (hp : 5 ≤ p) (h : Free B) (hn : B.card = 3)
    (hl : (off B).card < 2*B.card) :
    Similar B (base p) ∧ ((p = 7 ∧ (off B).card = 4) ∨ (11 ≤ p ∧ (off B).card = 5)) := by
  have hs := low_three h hp hn hl
  refine ⟨hs,?_⟩
  by_cases he : 11 ≤ p
  · have := (three_wall he).1
    have := hs.off_card
    exact .inr ⟨he,by omega⟩
  have h6 := quantitative h (double_prime (by omega)) (triple_prime (by omega))
  rw [mass,hn] at h6
  have := p_card (values B)
  have := split_card B
  have h7 : p = 7 := by
    have hp' := Fact.out (p := p.Prime)
    have : 6 ≤ p := by omega
    interval_cases p <;> first | omega | exact absurd hp' (by decide)
  subst p
  exact .inl ⟨rfl,hs.off_card.trans triple_facts.1⟩

def Exceptional (A B : Finset (ZMod p)) :=
  (loss A B = 3 ∧ Similar (centres A B) (base p) ∧
    ((p = 7 ∧ (A ∪ B).card = 3) ∨ (11 ≤ p ∧ (A ∪ B).card + 5 = p))) ∨
  (loss A B = 4 ∧
    ((p = 11 ∧ Similar (centres A B) (quad p 4) ∧ (A ∪ B).card = 4) ∨
     (p = 13 ∧ Similar (centres A B) (quad p 9) ∧
        ((A ∪ B).card = 6 ∨ (A ∪ B).card = 7))))

theorem exception_iff (hp : 5 ≤ p) (he : 3 ≤ loss A B) :
    p < (A ∪ B).card + 2*loss A B ↔ Exceptional A B := by
  constructor
  · intro h
    have hf := centres_free A B (double_prime (by omega))
    have hl := capacity A B
    have hc := loss_eq A B (double_prime (by omega))
    have hu : (centres A B).card ≤ (A ∪ B).card :=
      card_le_card (((centres_sub A B).trans inter_subset_left).trans subset_union_left)
    by_cases h5 : 5 ≤ loss A B
    · exact False.elim (h.not_ge (arbitrary_pair h5))
    by_cases h3 : loss A B = 3
    · obtain ⟨hs,hh⟩ := three_cases hp hf (by omega) (by omega)
      refine .inl ⟨h3,hs,?_⟩
      rcases hh with ⟨h7,ho⟩|⟨h11,ho⟩
      · exact .inl ⟨h7,by omega⟩
      · exact .inr ⟨h11,by omega⟩
    refine .inr ⟨by omega,?_⟩
    obtain ⟨_,_,_,_,h7,h6,_⟩ := small_facts
    rcases low_four hf (by omega) (by omega) with ⟨rfl,hs⟩|⟨rfl,hs⟩
    · have := hs.off_card
      exact .inl ⟨rfl,hs,by omega⟩
    · have := hs.off_card
      exact .inr ⟨rfl,hs,by omega⟩
  · rintro (⟨_,_,⟨_,_⟩|⟨_,_⟩⟩|⟨_,⟨_,_,_⟩|⟨_,_,_⟩⟩) <;> omega

theorem uniform (hp : 5 ≤ p) (A B : Finset (ZMod p)) :
    (A ∪ B).card + 2*loss A B ≤ p+2 := by
  have := p_card (A ∪ B)
  by_cases hh : p < (A ∪ B).card + 2*loss A B
  · by_cases he : 3 ≤ loss A B
    · rcases (exception_iff hp he).mp hh with
        ⟨_,_,⟨_,_⟩|⟨_,_⟩⟩|⟨_,⟨_,_,_⟩|⟨_,_,_⟩⟩ <;> omega
    have h2 := double_prime (p := p) (by omega)
    have hf := centres_free A B h2
    have hl := capacity A B
    have hc := loss_eq A B h2
    by_cases ht : (centres A B).card = 2
    · have hi := quantitative hf h2 (triple_prime (by omega))
      rw [mass,ht] at hi
      omega
    omega
  omega

end Reflection
