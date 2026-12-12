module

public import L14.Witness
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open Finset
open scoped BigOperators

namespace Mills017

def vertexPrice (i : Fin 14) : ℕ :=
  (![3,5,5,5,5,6,5,6,5,5,5,6,5,3] : Fin 14 → ℕ) i

theorem price_mass : (∑ i, vertexPrice i) = 69 := by decide

theorem price_pos : ∀ i, 0 < vertexPrice i := by decide

def edgePrice (p : L14.Edge) : ℕ := ∑ i ∈ p, vertexPrice i

private def barkerEdge (e : Fin 14) : L14.Edge := (L14.witnessData e).1

private def barkerList : List L14.Edge := (List.finRange 14).map barkerEdge

private theorem barkerList_mem (p : L14.Edge) : p ∈ barkerList ↔ p ∈ L14.witness := by
  simp [barkerList, L14.witness, barkerEdge]

private theorem price_mono {q p : L14.Edge} (hp : q ⊆ p) : edgePrice q ≤ edgePrice p :=
  Finset.sum_le_sum_of_subset hp

private theorem price_strict {q p : L14.Edge} (hp : q ⊆ p) (he : q ≠ p) :
    edgePrice q < edgePrice p := by
  have hne : (p \ q).Nonempty :=
    Finset.sdiff_nonempty.mpr (fun h => he (Finset.Subset.antisymm hp h))
  have hpos : 0 < ∑ i ∈ p \ q, vertexPrice i :=
    Finset.sum_pos (fun i _ => price_pos i) hne
  have hadd : (∑ i ∈ p \ q, vertexPrice i) + edgePrice q = edgePrice p :=
    Finset.sum_sdiff hp
  omega

-- Enumerate inexpensive hitting sets by adjoining a vertex of the next unhit edge.
private def chargeSearch (s : L14.Edge) : List L14.Edge → Bool
  | [] => if edgePrice s ≤ 21 then decide (edgePrice s = 21 ∧ s ∈ L14.witness) else true
  | e :: es =>
    if edgePrice s ≤ 21 then
      if (s ∩ e).Nonempty then chargeSearch s es
      else (List.finRange 14).all (fun i => if i ∈ e then chargeSearch (insert i s) es else true)
    else true

private theorem chargeSearch_sound (s p : L14.Edge) (es : List L14.Edge)
    (hs : s ⊆ p) (hp : edgePrice p ≤ 21) (hh : ∀ e ∈ es, (p ∩ e).Nonempty)
    (hok : chargeSearch s es = true) :
    edgePrice p = 21 ∧ p ∈ L14.witness := by
  induction es generalizing s with
  | nil =>
    have he : edgePrice s = 21 ∧ s ∈ L14.witness := by
      simpa [chargeSearch, (price_mono hs).trans hp] using hok
    have heq : s = p := by
      by_contra hn
      have hlt := price_strict hs hn
      omega
    simpa [heq] using he
  | cons e es ih =>
    have ht : ∀ q ∈ es, (p ∩ q).Nonempty := fun q hq => hh q (by simp [hq])
    by_cases hx : (s ∩ e).Nonempty
    · apply ih s hs ht
      simpa [chargeSearch, (price_mono hs).trans hp, hx] using hok
    · obtain ⟨i, hi⟩ := hh e (by simp)
      have ha : (List.finRange 14).all
          (fun i => if i ∈ e then chargeSearch (insert i s) es else true) = true := by
        simpa only [chargeSearch, ite_eq_left ((price_mono hs).trans hp), ite_eq_right hx] using hok
      have hiok := List.all_eq_true.mp ha i (List.mem_finRange i)
      rw [ite_eq_left (mem_inter.mp hi).2] at hiok
      exact ih (insert i s) (insert_subset (mem_inter.mp hi).1 hs) ht hiok

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem chargeSearch_checked : chargeSearch ∅ barkerList = true := by decide

private theorem barkerPrice : ∀ e, edgePrice (barkerEdge e) = 21 := by decide

theorem compatiblePrice (p : L14.Edge)
    (h : ∀ q ∈ L14.witness, (p ∩ q).Nonempty) :
    21 ≤ edgePrice p ∧ (edgePrice p = 21 ↔ p ∈ L14.witness) := by
  have check (hp : edgePrice p ≤ 21) : edgePrice p = 21 ∧ p ∈ L14.witness :=
    chargeSearch_sound ∅ p barkerList (empty_subset _) hp
      (fun q hq => h q ((barkerList_mem q).mp hq)) chargeSearch_checked
  refine ⟨?_, fun hp => (check hp.le).2, ?_⟩
  · by_contra hn
    have hk := (check (by omega)).1
    omega
  · intro hp
    obtain ⟨e, _, rfl⟩ := mem_image.mp hp
    exact barkerPrice e
private theorem barkerEdge_injective : Function.Injective barkerEdge := by
  change ∀ a b : Fin 14, barkerEdge a = barkerEdge b → a = b
  decide

private theorem barker_sum (f : L14.Edge → ℝ) :
    (∑ e, f (barkerEdge e)) = ∑ p ∈ L14.witness, f p :=
  (sum_image (fun _ _ _ _ h => barkerEdge_injective h)).symm

/-- Integer coefficients of 63 times the inverse of the Barker incidence matrix. -/
private def inverseCoeff (r c : Fin 14) : ℤ :=
  (![![-3,-5,-5,-5,-5,-6,-5,-6,-5,16,16,15,16,-3],
     ![36,-3,-3,-3,-3,9,-3,9,-3,-3,-3,9,-3,-27],
     ![-3,-5,-5,16,16,15,-5,-6,-5,-5,-5,-6,16,-3],
     ![-3,-5,-5,-5,-5,-6,16,15,16,-5,-5,-6,16,-3],
     ![-3,-5,16,-5,-5,15,-5,-6,16,16,-5,-6,-5,-3],
     ![-3,-5,16,-5,16,-6,16,-6,-5,-5,-5,15,-5,-3],
     ![-3,16,-5,-5,-5,15,16,-6,-5,-5,16,-6,-5,-3],
     ![-3,-5,16,16,-5,-6,-5,15,-5,-5,16,-6,-5,-3],
     ![9,-6,-6,-6,15,-3,-6,-3,15,-6,15,-3,-6,9],
     ![-3,16,-5,-5,16,-6,-5,15,-5,16,-5,-6,-5,-3],
     ![-3,16,-5,16,-5,-6,-5,-6,16,-5,-5,15,-5,-3],
     ![9,-6,-6,15,-6,-3,15,-3,-6,15,-6,-3,-6,9],
     ![9,15,15,-6,-6,-3,-6,-3,-6,-6,-6,-3,15,9],
     ![-27,-3,-3,-3,-3,9,-3,9,-3,-3,-3,9,-3,36]] : Fin 14 → Fin 14 → ℤ) r c

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem inverse_incidence : ∀ e f : Fin 14,
    (∑ i, if i ∈ barkerEdge f then inverseCoeff e i else 0) =
      if e = f then 63 else 0 := by
  decide

set_option maxHeartbeats 2000000 in
/-- On the fixed Barker support, the vertex loads determine the edge weights. -/
theorem weights_eq_of_load_eq (w : L14.Edge → ℝ)
    (h : ∀ i, L14.load L14.witness w i = 21) :
    ∀ p ∈ L14.witness, w p = (L14.witnessWeight p : ℝ) := by
  let d (e : Fin 14) := w (barkerEdge e) - (L14.witnessWeight (barkerEdge e) : ℝ)
  have hz (i : Fin 14) : (∑ e, if i ∈ barkerEdge e then d e else 0) = 0 := by
    have he (e : Fin 14) : (if i ∈ barkerEdge e then d e else 0) =
        (if i ∈ barkerEdge e then w (barkerEdge e) else 0) -
        (if i ∈ barkerEdge e then (L14.witnessWeight (barkerEdge e) : ℝ) else 0) := by
      by_cases hi : i ∈ barkerEdge e
      · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi]
      · simp only [ite_eq_right hi, sub_zero]
    have hw : L14.load L14.witness (fun p => (L14.witnessWeight p : ℝ)) i = 21 := by
      change (∑ p ∈ L14.witness, if i ∈ p then (L14.witnessWeight p : ℝ) else 0) = 21
      exact_mod_cast L14.witness_loads i
    simp only [he, sum_sub_distrib]
    rw [barker_sum (fun p => if i ∈ p then w p else 0),
      barker_sum (fun p => if i ∈ p then (L14.witnessWeight p : ℝ) else 0)]
    change L14.load L14.witness w i -
      L14.load L14.witness (fun p => (L14.witnessWeight p : ℝ)) i = 0
    rw [h i, hw, sub_self]
  have hentry (e f : Fin 14) :
      (∑ i, if i ∈ barkerEdge f then (inverseCoeff e i : ℝ) else 0) =
        if e = f then 63 else 0 := by
    have hh := congrArg (fun z : ℤ => (z : ℝ)) (inverse_incidence e f)
    simpa only [Int.cast_sum, apply_ite, Int.cast_zero, Int.cast_ofNat] using hh
  have hd (e : Fin 14) : d e = 0 := by
    have hsum : 63 * d e = 0 := calc
      63 * d e = ∑ f : Fin 14, (if e = f then 63 else 0) * d f := by
        simp [ite_mul]
      _ = ∑ f : Fin 14, ∑ i : Fin 14,
          (inverseCoeff e i : ℝ) * (if i ∈ barkerEdge f then d f else 0) := by
        apply sum_congr rfl
        intro f _
        rw [← hentry, sum_mul]
        exact sum_congr rfl (fun i _ => by
          by_cases hi : i ∈ barkerEdge f <;> simp [hi])
      _ = 0 := by rw [sum_comm]; simp only [← mul_sum, hz, mul_zero, sum_const_zero]
    exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)
  intro p hp
  obtain ⟨e, _, rfl⟩ := mem_image.mp hp
  exact sub_eq_zero.mp (hd e)

end Mills017
