module

public import Lemma039.LatinShortScale
public import Lemma039.LatinShortPrefix

@[expose] public section

open LatinGrid LatinRepair Finset
noncomputable section
namespace LatinShort
variable {N n k q h t : ℕ} {D : Finset (Fin N)}

/-- A uniform transfer at arbitrary reference positions, including atoms
and cuts exterior to the board. The two length parameters h and t differ. -/
theorem retained_window (P : Layout k N) (e : Enum D n)
    (Z : Fin k → Fin N → ℝ) (F : Fin N → ℝ → ℝ)
    {L A δ ρ : ℝ} (hn : 0 < n) (hk : 0 < k)
    (pref : Prefix P D L)
    (nearby : ∀ i x, |((P i x).val:ℝ) + 1/2 - Z i x| ≤ A)
    (edge : ∀ x u, |count Z x u - F x u| ≤ δ)
    (slope : ∀ x a b, a ≤ b → F x b - F x a ≤ ρ*(b-a))
    (x : Fin n) (a b : ℕ) (hab : a ≤ b) :
    (window (shrink P e) x a b:ℝ) ≤
      (ρ*((N:ℝ)/n))*((b:ℝ)-a) + 2*δ + 2*(ρ*((N:ℝ)/n))*slack N n D.card L A := by
  have hZ := after_midpoint P e Z pref nearby
  have hz : 0 ≤ slack N n D.card L A := (abs_nonneg _).trans (hZ ⟨0,hk⟩ x)
  exact window_from_counts (shrink P e) (scaledZ e Z) (scaledF e F) hz hZ
    (scaled_edge e Z F hn edge) (scaled_slope e F hn slope) x a b hab

theorem retained_repair (P : Layout k N) (e : Enum D n)
    (Z : Fin k → Fin N → ℝ) (F : Fin N → ℝ → ℝ)
    {L A δ ρ : ℝ} (hn : 0 < n) (hk : 0 < k)
    (pref : Prefix P D L)
    (nearby : ∀ i x, |((P i x).val:ℝ) + 1/2 - Z i x| ≤ A)
    (edge : ∀ x u, |count Z x u - F x u| ≤ δ)
    (slope : ∀ x a b, a ≤ b → F x b - F x a ≤ ρ*(b-a))
    (hd : (q:ℝ)*(ρ*((N:ℝ)/n)) ≤ q-1)
    (he : 3*(2*δ + 2*(ρ*((N:ℝ)/n))*slack N n D.card L A) ≤ 131072*(q:ℝ)*h)
    (hq : 2 ≤ q) (hh : 0 < h) (hw : 4*width q h ≤ n) (hl : n ≤ 2^(6*h-1))
    (ht : 0 < t) (hkt : k ≤ t^2) :
    ∃ R : LatinRectangle.Rectangle k n, Good (shrink P e) R t (width q h) := by
  have hZ := after_midpoint P e Z pref nearby
  have hz : 0 ≤ slack N n D.card L A :=
    (abs_nonneg _).trans (hZ ⟨0,hk⟩ ⟨0,hn⟩)
  exact repair_counts (shrink P e) (scaledZ e Z) (scaledF e F) hz hZ
    (scaled_edge e Z F hn edge) (scaled_slope e F hn slope) hd he hq hh hw hl ht hkt

end LatinShort
end
