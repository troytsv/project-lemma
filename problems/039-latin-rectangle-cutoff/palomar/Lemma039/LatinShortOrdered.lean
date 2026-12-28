module

public import Lemma039.LatinShortWindow
public import Lemma039.LatinRefActual

@[expose] public section

/-! The same draw and order before and after selecting the surviving labels.
No assumption about independence, tied keys or ordering the new labels. -/
open Finset LatinPhase LatinCalibration LatinRef
noncomputable section
namespace LatinShort
variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] {τ : E → E}
  {m p k N n q h t : ℕ} [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)}
  {D : Finset (Fin N)} {L : ℝ}

theorem ordered_window (ht : Function.Involutive τ) (hp : cutoff E ≤ width p)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) (hT : Transversal T)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin N ≃ ↥(symbols E T))
    (draw : Fin k → E × Bool) (P : LatinGrid.Layout k N)
    (order : Ordered z (fun i => maps p τ (draw i)) r c P)
    (e : Enum D n) (hn : 0 < n) (hk : 0 < k) (pref : Prefix P D L)
    (x : Fin n) (a b : ℕ) (hab : a ≤ b) :
    (LatinGrid.window (shrink P e) x a b:ℝ) ≤
      (rate m E (slope p (lipK E))*((N:ℝ)/n))*((b:ℝ)-a) + 4*(B m:ℝ) +
      2*(rate m E (slope p (lipK E))*((N:ℝ)/n))*slack N n D.card L (pad E (marginN E)) := by
  have hW := retained_window P e _ _ hn hk pref (realized_near ht hp z neg hT r c draw P order)
    (edge z hT r c (baseline (standard ht) (margin_pos E).le
      (ready (K:=lipK E) (N:=marginN E) hp)))
    (expected_step hT r c (slope_nonneg p (standard ht)) (slope_step p (standard ht))) x a b hab
  rw [← mul_assoc (2:ℝ) 2, show (2:ℝ)*2 = 4 by norm_num] at hW
  exact hW

theorem ordered_repair (ht : Function.Involutive τ) (hp : cutoff E ≤ width p)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) (hT : Transversal T)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin N ≃ ↥(symbols E T))
    (draw : Fin k → E × Bool) (P : LatinGrid.Layout k N)
    (order : Ordered z (fun i => maps p τ (draw i)) r c P)
    (e : Enum D n) (hn : 0 < n) (hk : 0 < k) (pref : Prefix P D L)
    (density : (q:ℝ)*(rate m E (slope p (lipK E))*((N:ℝ)/n)) ≤ q-1)
    (space : 3*(4*(B m:ℝ) + 2*(rate m E (slope p (lipK E))*((N:ℝ)/n))*
      slack N n D.card L (pad E (marginN E))) ≤ 131072*(q:ℝ)*h)
    (hq : 2 ≤ q) (hh : 0 < h) (hw : 4*LatinGrid.width q h ≤ n) (hl : n ≤ 2^(6*h-1))
    (ht' : 0 < t) (hkt : k ≤ t^2) :
    ∃ R : LatinRectangle.Rectangle k n,
      LatinRepair.Good (shrink P e) R t (LatinGrid.width q h) :=
  retained_repair P e _ _ hn hk pref (realized_near ht hp z neg hT r c draw P order)
    (edge z hT r c (baseline (standard ht) (margin_pos E).le
      (ready (K:=lipK E) (N:=marginN E) hp)))
    (expected_step hT r c (slope_nonneg p (standard ht)) (slope_step p (standard ht)))
    density (by rw [← mul_assoc (2:ℝ) 2, show (2:ℝ)*2 = 4 by norm_num]; exact space) hq hh hw hl ht' hkt

end LatinShort
end
