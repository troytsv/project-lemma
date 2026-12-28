module

public import Lemma039.LatinRefBase

@[expose] public section

/-! The only constraint on a realization is the ordering of distinct keys.
    The row profile is indexed once per row, not once per symbol. -/
open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinRef

variable {E : Type*} [Fintype E] {m p k n : ℕ} [NeZero m] {T : Finset (ZMod p)}

def Ordered (z : E → H m) (G : Fin k → E → ℝ → ℝ)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T)) (P : LatinGrid.Layout k n) :=
  ∀ i x y, rowKey z (G i) (r i).val (c x).val < rowKey z (G i) (r i).val (c y).val →
    P i x < P i y

/-- The order condition always has realizations. Choose any fixed tie priority. -/
theorem has_order (z : E → H m) (G : Fin k → E → ℝ → ℝ)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T)) :
    ∃ P, Ordered z G r c P := by
  let rank (i : Fin k) (x : Fin n) :=
    priorCount (symbols E T) (rowKey z (G i) (r i).val) (c x).val
  refine ⟨fun i => LatinGrid.sorted (rank i),?_⟩
  intro i x y h
  apply LatinGrid.sorted_lt
  refine lt_of_lt_of_le ?_ (Nat.le_add_right _ _)
  apply card_lt_card
  refine ⟨fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,((mem_filter.mp ha).2).trans h⟩,?_⟩
  intro back
  have hmem := @back (c x).val (mem_filter.mpr ⟨(c x).property,h⟩)
  exact lt_irrefl _ (mem_filter.mp hmem).2

def pad (E : Type*) [Fintype E] (N : ℝ) : ℝ := (Fintype.card E:ℝ)*(3+32*N)

theorem pad_nonneg (E : Type*) [Fintype E] {N : ℝ} (hN : 0 ≤ N) : 0 ≤ pad E N := by
  unfold pad
  positivity

variable [DecidableEq E] [Nonempty E] [Fact p.Prime] {τ : E → E} {N : ℝ}

theorem sorted_near (ht : Function.Involutive τ) (f : Signal τ) (hN : 0 ≤ N)
    (ok : eps p * LatinCalibration.scale f.K N ≤ 1/2)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a)
    (hT : Transversal T) (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T))
    (draw : Fin k → E × Bool) (P : LatinGrid.Layout k n)
    (order : Ordered z (fun i => choice p f N (draw i)) r c P) (i : Fin k) (x : Fin n) :
    |((P i x).val:ℝ) + 1/2 - reference z (baseG p f) r c i x| ≤ pad E N := by
  let u := score (theta (r i).val.1 (z (c x).val.1)) ((r i).val.2 * (c x).val.2)
  let g := choice p f N (draw i)
  let y := g (c x).val.1 u
  let y₀ := baseG p f (c x).val.1 u
  have hj : (r i).val.2 ∈ T := (mem_product.mp (r i).property).2
  have height : |((P i x).val:ℝ)+1/2 - n*y| ≤ 3*(Fintype.card E:ℝ) :=
    observed_rank hT hj (choice_sym p ht f N z neg (draw i)) (r i).val.1
      (balance ht f hN ok (draw i)) c (P i) (order i) x
  obtain ⟨hn,size⟩ := board_size hT c
  have hu : 0 ≤ u ∧ u ≤ 1 := folded_bounds _
  have spread : |y-y₀| ≤ 64*N/width p :=
    move_key ht f hN ok (draw i) (c x).val.1 u hu.1 hu.2
  have step : |(n:ℝ)*y-n*y₀| ≤ 32*N*(Fintype.card E:ℝ) := by
    rw [← mul_sub,abs_mul,abs_of_pos hn]
    refine (mul_le_mul_of_nonneg_left spread hn.le).trans_eq ?_
    rw [← mul_div_assoc, div_eq_iff (wide p).ne']
    linarith only [congrArg (fun t : ℝ => N*t) size]
  change |((P i x).val:ℝ) + 1/2 - n*y₀| ≤ _
  refine (abs_sub_le _ ((n:ℝ)*y) _).trans (le_trans (add_le_add height step) ?_)
  exact le_of_eq (by unfold pad; ring)

end LatinRef
end
