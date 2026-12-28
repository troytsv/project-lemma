module

public import Lemma039.LatinActualStage
public import Lemma039.LatinGrowthRays

@[expose] public section

/-! The support is fixed before the large primes. It is allowed to depend
on tolerance at and below the critical density. -/
open LatinGrowth LatinSelect
noncomputable section
namespace LatinActual

def Along (a η G : ℝ) (M q : ℕ) : Prop :=
  ∀ A : ℕ, ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
    let m := modulus M p
    let C := classes m a
    let k := height m p
    5 ≤ p ∧ 2 ≤ m ∧ m^96 ≤ p ∧ A < k ∧
      (a ≤ cutoff → m^2 < C ∧ 0 < charge m C) ∧
      (cutoff < a → C ≤ m^2 ∧ charge m C = 0) ∧
      Sizes a m p k (full C p) ∧ Ready a η G m p q

variable {a η G : ℝ} {M q : ℕ}

theorem along_of_price (supply : Producer G)
    (h : ∀ A : ℕ, ∃ P : ℕ, ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime],
      Forecast a η G (modulus M p) p q A) :
    Along a η G M q := by
  intro A
  obtain ⟨P,large⟩ := h A
  refine ⟨P,?_⟩
  intro p hp prime
  let : Fact p.Prime := ⟨prime⟩
  have f := large p hp
  have st := f.1
  exact ⟨st.field,st.mod_ge,st.large,st.late,st.copies,st.simple,st.widths,arrange f supply⟩

theorem along (a η : ℝ) (ha : 1/2 ≤ a) (ht : a < 1) (he : 0 < η) :
    ∃ M q : ℕ, 2 ≤ M ∧ 2 ≤ q ∧ ∀ G : ℝ, 0 ≤ G → Producer G → Along a η G M q := by
  obtain ⟨M,q,hm,hq,go⟩ := price a η ha ht he
  exact ⟨M,q,hm,hq,fun G hG supply => along_of_price supply (go G hG)⟩

theorem strictly (a : ℝ) (ha : cutoff < a) (ht : a < 1) :
    ∃ M q : ℕ, 2 ≤ M ∧ 2 ≤ q ∧ ratio M < a ∧
      ∀ η : ℝ, 0 < η → ∀ G : ℝ, 0 ≤ G → Producer G → Along a η G M q := by
  obtain ⟨M,q,hm,hq,d,go⟩ := strict_price a ha ht
  exact ⟨M,q,hm,hq,d,fun η he G hG supply => along_of_price supply (go η he G hG)⟩

theorem Along.many (s : Along a η G M q) :
    ∀ A : ℕ, ∃ m p : ℕ, A < height m p ∧
      Sizes a m p (height m p) (full (classes m a) p) ∧ Ready a η G m p q := by
  intro A
  obtain ⟨P,h⟩ := s A
  obtain ⟨p,hp,pr,_,_⟩ := late_prime P A
  obtain ⟨_,_,_,late,_,_,sizes,ready⟩ := h p hp pr
  exact ⟨modulus M p,p,late,sizes,ready⟩

end LatinActual
end
