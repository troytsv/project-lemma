module

public import Lemma039.RateInputs

@[expose] public section

open Finset LatinPhase LatinCalibration LatinRectangle
noncomputable section
namespace LatinBridge

variable {m p s : ℕ} [NeZero m] [Fact p.Prime] {S : Finset (H m)}
  {T : Finset (ZMod p)} {K δ : ℝ} {μ : Law (Copies S × Bool)}

/-- One copy configuration and one successful realization, with a
single application of the duplicate-pair accounting. -/
theorem field_score (hm : 2 ≤ m) (hs : Stable Neg.neg S) (hp : 5 ≤ p)
    (hT : Transversal T) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (g : Ready (Copies S) p (symbols (Copies S) T).card s δ)
    (hpay : ((rows m T).card:ℝ)/2 * LatinPhase.allowance p (symbols (Copies S) T).card
      (near (Copies S) p) (bill (Copies S) p) (LatinDisc.rate p K) ≤ δ/3)
    (law : LawAt hs p K μ)
    (r : Fin (rows m T).card ≃ ↥(rows m T))
    (c : Fin (symbols (Copies S) T).card ≃ ↥(symbols (Copies S) T))
    (sample : Sample hs μ T r c) :
    ∃ R : Rectangle (rows m T).card (symbols (Copies S) T).card,
      LatinSelect.score R ≤ 2*(B m:ℝ)*S.card/(3*((m^2+S.card:ℕ):ℝ)^2) + δ := by
  have h : B m < Fintype.card (Copies S) := by
    rw [card_copies]
    exact lt_of_lt_of_le (LatinSelect.primitive_lt hm) (Nat.le_add_right _ _)
  have hk : (rows m T).card ≤ (symbols (Copies S) T).card := by
    rw [row_count,symbol_count]
    exact Nat.mul_le_mul_right _ h.le
  obtain ⟨draw,P,order,pay⟩ := sample
  obtain ⟨R,_,hR⟩ := physical h g hk hd hd1 (copy_involution hs) (forgetCopy S)
    (copy_phase hs) hT r c draw P order pay
  refine ⟨R,?_⟩
  have hmid := duplicate_bill hs hp hT law
  rw [Nat.cast_add,Nat.cast_pow]
  linarith only [hR,hmid,hpay]

end LatinBridge
end
