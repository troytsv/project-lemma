module

public import Lemma039.LatinRefOrder
public import Lemma039.LatinUniform

@[expose] public section

/-! Realizations of the pinned profiles on the actual board. No use of
    moments of the selected law, independent tie orders or averaging. -/
open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinRef

variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E] {τ : E → E}
  {m p k n q s t : ℕ} [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)}

/-- The pre-correction inverse gives one common reference for each label. -/
theorem realized_near (ht : Function.Involutive τ) (hp : cutoff E ≤ width p)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) (hT : Transversal T)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T))
    (draw : Fin k → E × Bool) (P : LatinGrid.Layout k n)
    (order : Ordered z (fun i => maps p τ (draw i)) r c P)
    (i : Fin k) (x : Fin n) :
    |((P i x).val:ℝ)+1/2 - reference z (baseG p (standard ht)) r c i x| ≤
      pad E (marginN E) :=
  sorted_near ht (standard ht) (margin_pos E).le
    (ready (K:=lipK E) (N:=marginN E) hp) z neg hT r c draw P order i x

/-- Equation (12) with every error term explicit. -/
theorem realized_window (ht : Function.Involutive τ) (hp : cutoff E ≤ width p)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) (hT : Transversal T)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T))
    (draw : Fin k → E × Bool) (P : LatinGrid.Layout k n)
    (order : Ordered z (fun i => maps p τ (draw i)) r c P)
    (x : Fin n) (a b : ℕ) (hab : a ≤ b) :
    (LatinGrid.window P x a b:ℝ) ≤ rate m E (slope p (lipK E))*((b:ℝ)-a) +
      4*(B m:ℝ) + 2*rate m E (slope p (lipK E))*pad E (marginN E) :=
  window z hT r c
    (baseline (standard ht) (margin_pos E).le (ready (K:=lipK E) (N:=marginN E) hp))
    (slope_nonneg p (standard ht)) (slope_step p (standard ht))
    P (pad_nonneg E (margin_pos E).le)
    (realized_near ht hp z neg hT r c draw P order) x a b hab

theorem realized_repair (ht : Function.Involutive τ) (hp : cutoff E ≤ width p)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) (hT : Transversal T)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T))
    (draw : Fin k → E × Bool) (P : LatinGrid.Layout k n)
    (order : Ordered z (fun i => maps p τ (draw i)) r c P)
    (density : (q:ℝ)*rate m E (slope p (lipK E)) ≤ q-1)
    (space : 3*(4*(B m:ℝ)+2*pad E (marginN E)) ≤ 131072*(q:ℝ)*s)
    (hq : 2 ≤ q) (hs : 0 < s) (hw : 4*LatinGrid.width q s ≤ n)
    (hn : n ≤ 2^(6*s-1)) (ht' : 0 < t) (hk : k ≤ t^2) :
    ∃ R : LatinRectangle.Rectangle k n, LatinRepair.Good P R t (LatinGrid.width q s) := by
  have qpos : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have h₁ : rate m E (slope p (lipK E)) ≤ 1 :=
    (mul_le_mul_iff_right₀ qpos).mp (by linarith only [density])
  have h₂ := mul_le_mul_of_nonneg_right h₁ (pad_nonneg E (margin_pos E).le)
  exact repaired z hT r c
    (baseline (standard ht) (margin_pos E).le (ready (K:=lipK E) (N:=marginN E) hp))
    (slope_nonneg p (standard ht)) (slope_step p (standard ht))
    P (pad_nonneg E (margin_pos E).le)
    (realized_near ht hp z neg hT r c draw P order)
    density (by change 3*(4*(B m:ℝ)+2*rate m E (slope p (lipK E))*pad E (marginN E)) ≤ _
                linarith only [space,h₂]) hq hs hw hn ht' hk

end LatinRef
end
