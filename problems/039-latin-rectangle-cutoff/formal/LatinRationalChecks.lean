import LatinRationalRay
import PointControl

open Finset LatinPhase LatinRectangle
noncomputable section
namespace LatinRay

/-- Removing zero leaves an actual set of 35 classes. These finite label
counts do not assert the small-score conclusion at the prime 5. -/
theorem labels :
    let S := (univ : Finset (H 6)).erase 0
    B 6 = 24 ∧ S.card = 35 ∧ Stable Neg.neg S ∧
    LatinLaw.aliasPrice (fun a : ↥S => a.val) = 0 ∧
    Transversal pair5 ∧ (rows 6 pair5).card = 48 ∧
    (symbols (H 6) pair5).card = 72 ∧ (symbols ↥S pair5).card = 70 := by
  let S := (univ : Finset (H 6)).erase 0
  have h : S.card = 35 := by
    rw [show S = (univ : Finset (H 6)).erase 0 from rfl,card_erase_of_mem (mem_univ _),
      card_univ,card_H]
    decide
  have hs : Stable Neg.neg S := by intro a; simp [S]
  obtain ⟨ht,hr,hc,_⟩ := LatinSelect.six_five
  refine ⟨genuine_six.1,h,hs,LatinLaw.no_alias Subtype.val_injective,ht,hr,hc,?_⟩
  change (symbols ↥S pair5).card = 70
  rw [symbol_count,Fintype.card_coe,h,show pair5.card = 2 by decide]

/-- The full and proper class counts work simultaneously on the same
prime tail, conditional only on the subset ordered input. -/
theorem two_sizes (ordered : SubsetInput) (ε : ℝ) (he : 0 < ε) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
      let k := 24*((p-1)/2)
      let n := 36*((p-1)/2)
      let l := 35*((p-1)/2)
      5 ≤ p ∧ 2 ≤ k ∧ k < l ∧ (k:ℝ)/n = 2/3 ∧ (k:ℝ)/l = 24/35 ∧
      (∃ R : Rectangle k n, LatinSelect.score R < ε) ∧
        ∃ R : Rectangle k l, LatinSelect.score R < ε := by
  obtain ⟨P,a⟩ := widths (m:=6) (C:=36) (u:=2) (v:=3) ordered
    (by decide) (by rw [genuine_six.1]; decide) (by decide) (by decide)
    (by rw [genuine_six.1]) ε he
  obtain ⟨Q,b⟩ := widths (m:=6) (C:=35) (u:=24) (v:=35) ordered
    (by decide) (by rw [genuine_six.1]; decide) (by decide) (by decide)
    (by rw [genuine_six.1]) ε he
  rw [genuine_six.1] at a b
  refine ⟨max P Q,fun p hp hpr => ?_⟩
  obtain ⟨h5,hk,_,_,_,ha,_,_,ra⟩ := a p (by omega) hpr
  obtain ⟨_,_,hl,_,_,hb,_,_,rb⟩ := b p (by omega) hpr
  exact ⟨h5,hk,hl,by simpa using ha,by simpa using hb,ra,rb⟩

/-- A duplicate survives even in a sign-compatible family. -/
theorem duplicate :
    let S : Finset (H 6) := {0}
    Stable Neg.neg S ∧ Function.Involutive (copyNeg (S:=S) (by intro a; simp [S])) ∧
      ¬ Function.Injective (forgetCopy S) ∧
      LatinLaw.aliasPrice (forgetCopy S) = 16/1369 := by
  let S : Finset (H 6) := {0}
  have hs : Stable Neg.neg S := by intro a; simp [S]
  refine ⟨hs,copy_involution hs,?_,?_⟩
  · intro inj
    have hx := inj (a₁:=Sum.inl 0) (a₂:=Sum.inr (⟨0,by simp [S]⟩ : ↥S)) rfl
    cases hx
  · rw [LatinLaw.copy_price,genuine_six.1]
    norm_num

/-- Deleting just one member of a two-element orbit still gives an
injection, but no compatible action even without requiring involutivity. -/
theorem sign_failure :
    let S := (univ : Finset (H 6)).erase (1,0)
    S.card = 35 ∧ LatinLaw.aliasPrice (fun a : ↥S => a.val) = 0 ∧
      ¬ ∃ τ : ↥S → ↥S, ∀ a, (τ a).val = -a.val := by
  let S := (univ : Finset (H 6)).erase (1,0)
  have h : S.card = 35 := by
    rw [show S = (univ : Finset (H 6)).erase (1,0) from rfl,card_erase_of_mem (mem_univ _),
      card_univ,card_H]
    decide
  refine ⟨h,LatinLaw.no_alias Subtype.val_injective,?_⟩
  rintro ⟨τ,hτ⟩
  let a : ↥S := ⟨-((1,0) : H 6),mem_erase.mpr ⟨by decide,mem_univ _⟩⟩
  have bad := hτ a
  change (τ a).val = - -((1,0) : H 6) at bad
  exact (mem_erase.mp (τ a).property).1 (bad.trans (neg_neg _))

/-- For a valid exact ratio above the cutoff one cannot discard the
prime threshold and demand every positive tolerance already at 5. -/
theorem early_prime :
    LatinSelect.cutoff < (8:ℝ)/9 ∧ B 3 = 8 ∧
      Nonempty (Rectangle 16 18) ∧
      ¬ ∃ L : Rectangle 16 18, LatinSelect.score L < 1/200 := by
  obtain ⟨h,_,_,hne,hgap,_⟩ := LatinSelect.finite_failure
  refine ⟨LatinSelect.cutoff_between.2.trans (by norm_num),h,hne,?_⟩
  exact fun ⟨L,hL⟩ => (hgap L).not_ge hL.le

end LatinRay
end
