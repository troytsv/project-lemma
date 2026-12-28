module

public import Lemma039.LatinRefCuts
public import Lemma039.LatinRepairReference

@[expose] public section

/-! Column-unit references on arbitrary row and symbol enumerations.
    Repetition of the underlying phase map is allowed. -/
open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinRef

theorem enum_card {U : Type*} {k : ℕ} {S : Finset U} (e : Fin k ≃ ↥S) :
    k = S.card := by simpa using Fintype.card_congr e

theorem enum_sum {U : Type*} {k : ℕ} {S : Finset U} (e : Fin k ≃ ↥S) (f : U → ℝ) :
    (∑ i, f (e i).val) = ∑ u ∈ S, f u := by
  classical
  refine sum_bij' (fun i _ => (e i).val) (fun u hu => e.symm ⟨u,hu⟩) ?_ ?_ ?_ ?_ ?_
  · exact fun i _ => (e i).property
  · exact fun _ _ => mem_univ _
  · exact fun i _ => e.symm_apply_apply i
  · intro u hu
    exact congrArg Subtype.val (e.apply_symm_apply ⟨u,hu⟩)
  · exact fun _ _ => rfl

variable {m p k n q s t : ℕ} [NeZero m] {T : Finset (ZMod p)}
  {E : Type*} [Fintype E] {F g : E → ℝ → ℝ}

def reference (z : E → H m) (g : E → ℝ → ℝ)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T)) (i : Fin k) (x : Fin n) :=
  (n:ℝ) * rowKey z g (r i).val (c x).val

def expected (k : ℕ) (F : E → ℝ → ℝ) (c : Fin n ≃ ↥(symbols E T))
    (x : Fin n) (u : ℝ) :=
  (k:ℝ) * F (c x).val.1 (clip (u/n))

def rate (m : ℕ) (E : Type*) [Fintype E] (A : ℝ) : ℝ :=
  ((B m:ℝ) / (Fintype.card E:ℝ))*A

variable [Fact p.Prime] [Nonempty E]

theorem board_size (hT : Transversal T) (c : Fin n ≃ ↥(symbols E T)) :
    (0 < (n:ℝ)) ∧ (2*(n:ℝ) = (Fintype.card E:ℝ)*width p) := by
  rw [enum_card c]
  refine ⟨?_,hT.symbol_count⟩
  rw [symbol_count]
  exact_mod_cast Nat.mul_pos (Fintype.card_pos (α:=E)) hT.positive

theorem edge (z : E → H m) (hT : Transversal T)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T))
    (hq : ∀ a, Quantile (F a) (g a)) (x : Fin n) (u : ℝ) :
    |LatinRepair.count (reference z g r c) x u - expected k F c x u| ≤ 2*(B m:ℝ) := by
  have hn := (board_size hT c).1
  let f (d : H m × ZMod p) := hit (rowKey z g d (c x).val) (u/n)
  have eq : LatinRepair.count (reference z g r c) x u = ∑ d ∈ rows m T, f d := by
    rw [← enum_sum r f]
    refine sum_congr rfl fun i _ => ?_
    simp only [f,reference,hit,le_div_iff₀ hn,mul_comm (n:ℝ)]
  have hx : (c x).val.2 ∈ T := (mem_product.mp (c x).property).2
  unfold expected
  rw [eq, enum_card r]
  exact reference_count hT hx (z (c x).val.1) (hq _) _

theorem expected_step (hT : Transversal T)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T))
    {A : ℝ} (ha : 0 ≤ A)
    (hl : ∀ a l u, 0 ≤ l → l ≤ u → u ≤ 1 → F a u - F a l ≤ A*(u-l))
    (x : Fin n) (l u : ℝ) (h : l ≤ u) :
    expected k F c x u - expected k F c x l ≤ rate m E A * (u-l) := by
  have hn := (board_size hT c).1
  have step := clip_step (div_le_div_of_nonneg_right h hn.le)
  have d := hl (c x).val.1 _ _ (clip_unit _).1 step.1 (clip_unit _).2
  have e := d.trans (mul_le_mul_of_nonneg_left step.2 ha)
  have ratio : (k:ℝ) / n = (B m:ℝ) / Fintype.card E := by
    rw [div_eq_div_iff hn.ne' (card_real_pos E).ne',enum_card r,enum_card c,
      row_count,symbol_count,Nat.cast_mul,Nat.cast_mul]
    ring
  unfold expected rate
  rw [← mul_sub,← ratio]
  refine (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg k)).trans_eq ?_
  ring

theorem window (z : E → H m) (hT : Transversal T)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T))
    (hq : ∀ a, Quantile (F a) (g a)) {A D : ℝ} (ha : 0 ≤ A)
    (hl : ∀ a l u, 0 ≤ l → l ≤ u → u ≤ 1 → F a u - F a l ≤ A*(u-l))
    (P : LatinGrid.Layout k n) (hd : 0 ≤ D)
    (hP : ∀ i x, |((P i x).val:ℝ) + 1/2 - reference z g r c i x| ≤ D)
    (x : Fin n) (a b : ℕ) (hab : a ≤ b) :
    (LatinGrid.window P x a b:ℝ) ≤
      rate m E A*((b:ℝ)-a) + 4*(B m:ℝ) + 2*rate m E A*D := by
  have hh := LatinRepair.window_from_counts P _ _ hd hP
    (edge z hT r c hq) (expected_step hT r c ha hl) x a b hab
  linarith only [hh]

theorem repaired (z : E → H m) (hT : Transversal T)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T))
    (hq : ∀ a, Quantile (F a) (g a)) {A D : ℝ} (ha : 0 ≤ A)
    (hl : ∀ a l u, 0 ≤ l → l ≤ u → u ≤ 1 → F a u - F a l ≤ A*(u-l))
    (P : LatinGrid.Layout k n) (hd : 0 ≤ D)
    (hP : ∀ i x, |((P i x).val:ℝ) + 1/2 - reference z g r c i x| ≤ D)
    (hslope : (q:ℝ)*rate m E A ≤ q-1)
    (he : 3*(4*(B m:ℝ)+2*rate m E A*D) ≤ 131072*(q:ℝ)*s)
    (hq' : 2 ≤ q) (hs : 0 < s) (hw : 4*LatinGrid.width q s ≤ n)
    (hn : n ≤ 2^(6*s-1)) (ht : 0 < t) (hk : k ≤ t^2) :
    ∃ R : LatinRectangle.Rectangle k n, LatinRepair.Good P R t (LatinGrid.width q s) :=
  LatinRepair.repair_counts P _ _ hd hP (edge z hT r c hq) (expected_step hT r c ha hl)
    hslope (by linarith only [he]) hq' hs hw hn ht hk

end LatinRef
end
