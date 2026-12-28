module

public import Lemma039.LatinActualStage

@[expose] public section

/-! The two target widths share a height. They may coincide. -/
open LatinGrowth LatinRectangle
noncomputable section
namespace LatinActual

def Both (a : ℝ) (ok : ∀ {k n : ℕ}, Rectangle k n → Prop) : Prop :=
  ∀ A : ℕ, ∃ k : ℕ, A < k ∧
    ∃ nF nC : ℕ, k ≤ nC ∧ nC ≤ nF ∧ nF ≤ nC + 1 ∧
    nF = ⌈(k : ℝ) / a⌉₊ ∧ nC = ⌊(k : ℝ) / a⌋₊ ∧
    ⌊a * (nF : ℝ)⌋₊ = k ∧ ⌈a * (nC : ℝ)⌉₊ = k ∧
    ∃ F : Rectangle k nF, ∃ C : Rectangle k nC, ok F ∧ ok C

def RoundedSmall : Prop :=
  ∀ a : ℝ, 1/2 ≤ a → a < 1 → ∀ η : ℝ, 0 < η →
    Both a (fun {_ _} X => LatinSelect.score X ≤ (2/3) * max (LatinSelect.cutoff - a) 0 + η)

def RoundedRate : Prop :=
  ∀ a : ℝ, LatinSelect.cutoff < a → a < 1 →
    ∃ K : ℝ, 0 < K ∧ Both a (fun {_ n} X => (n : ℝ) * LatinSelect.score X ^ 256 ≤ K)

theorem project {a η G : ℝ} {q : ℕ}
    (ok : ∀ {k n : ℕ}, Rectangle k n → Prop)
    (weaken : ∀ {k n : ℕ} (R : Rectangle k n), Meets a η G q R → ok R)
    (many : ∀ A : ℕ, ∃ m p : ℕ, A < height m p ∧
      Sizes a m p (height m p) (full (classes m a) p) ∧ Ready a η G m p q) :
    Both a ok := by
  intro A
  obtain ⟨m,p,large,w,ready⟩ := many A
  obtain ⟨_,_,_,boards⟩ := ready
  obtain ⟨F,_,hF⟩ := Realization.witness (boards (forFloor (height m p) a) w.order le_rfl)
  obtain ⟨C,_,hC⟩ := Realization.witness (boards (forCeil (height m p) a) le_rfl w.order)
  exact ⟨height m p, large, forFloor (height m p) a, forCeil (height m p) a,
    w.le, w.order, w.gap, rfl, rfl, w.floor_ok, w.ceil_ok, F, C, weaken F hF, weaken C hC⟩

end LatinActual
end
