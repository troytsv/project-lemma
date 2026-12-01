module

public import Mills017.BarkerChecks
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card

@[expose] public section

open Finset
open scoped BigOperators

namespace Mills018

private def row (f : Fin 14) : L14.Edge := (L14.witnessData f).1

private def good : Finset (Fin 14) := univ.filter fun f => (L14.witnessData f).2 = 5

private theorem good_card : good.card = 9 := by decide

private theorem row_card (f : Fin 14) (hf : f ∈ good) : (row f).card = 4 := by
  revert f
  decide

private def degree (i : Fin 14) : ℕ := ∑ f ∈ good, if i ∈ row f then 1 else 0

private theorem degree_le : ∀ i, degree i ≤ Mills017.vertexPrice i := by decide

private def residue (p : L14.Edge) (f : Fin 14) : ℕ := ((p ∩ row f).card - 1) % 3

private def charge (p : L14.Edge) : Prop :=
  21 + (∑ f ∈ good, residue p f) ≤ Mills017.edgePrice p

private instance (p : L14.Edge) : Decidable (charge p) := inferInstanceAs (Decidable (_ ≤ _))

private theorem charge_insert {p : L14.Edge} {i : Fin 14} (hi : i ∉ p)
    (hp : charge p) : charge (insert i p) := by
  have hr (f : Fin 14) :
      residue (insert i p) f ≤ residue p f + (if i ∈ row f then 1 else 0) := by
    by_cases hf : i ∈ row f
    · rw [residue, insert_inter_of_mem hf, card_insert_of_notMem (fun h => hi (mem_inter.mp h).1)]
      simp only [ite_eq_left hf, residue]
      omega
    · simp [residue, insert_inter_of_notMem hf, hf]
  have hsum := Finset.sum_le_sum (s := good) (fun f _ => hr f)
  rw [sum_add_distrib] at hsum
  change _ ≤ (∑ f ∈ good, residue p f) + degree i at hsum
  unfold charge at hp ⊢
  rw [Mills017.edgePrice, sum_insert hi]
  have hd := degree_le i
  change 21 + (∑ f ∈ good, residue p f) ≤ ∑ j ∈ p, Mills017.vertexPrice j at hp
  omega

private theorem charge_mono {s p : L14.Edge} (hsp : s ⊆ p) (hs : charge s) : charge p := by
  have h (t : L14.Edge) : charge (t ∪ s) := by
    induction t using Finset.induction_on with
    | empty => simpa using hs
    | @insert i t hi ih =>
      rw [insert_union]
      by_cases hx : i ∈ t ∪ s
      · rwa [insert_eq_of_mem hx]
      · exact charge_insert hx ih
  simpa [union_eq_left.mpr hsp] using h p

private def rows : List L14.Edge := (List.finRange 14).map row

private def search (s : L14.Edge) : List L14.Edge → Bool
  | [] => decide (charge s)
  | e :: es =>
    if charge s then true
    else if (s ∩ e).Nonempty then search s es
    else (List.finRange 14).all (fun i => if i ∈ e then search (insert i s) es else true)

private theorem search_sound (s p : L14.Edge) (es : List L14.Edge)
    (hs : s ⊆ p) (hh : ∀ e ∈ es, (p ∩ e).Nonempty)
    (hok : search s es = true) : charge p := by
  induction es generalizing s with
  | nil => exact charge_mono hs (of_decide_eq_true hok)
  | cons e es ih =>
    by_cases hc : charge s
    · exact charge_mono hs hc
    have ht : ∀ q ∈ es, (p ∩ q).Nonempty := fun q hq => hh q (by simp [hq])
    by_cases hx : (s ∩ e).Nonempty
    · exact ih s hs ht (by simpa [search, hc, hx] using hok)
    · obtain ⟨i, hi⟩ := hh e (by simp)
      have ha : (List.finRange 14).all
          (fun i => if i ∈ e then search (insert i s) es else true) = true := by
        simpa only [search, ite_eq_right hc, ite_eq_right hx] using hok
      have hiok := List.all_eq_true.mp ha i (List.mem_finRange i)
      rw [ite_eq_left (mem_inter.mp hi).2] at hiok
      exact ih (insert i s) (insert_subset (mem_inter.mp hi).1 hs) ht hiok

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem search_checked : search ∅ rows = true := by decide

private theorem compatible_charge (p : L14.Edge)
    (h : ∀ q ∈ L14.witness, (p ∩ q).Nonempty) : charge p := by
  refine search_sound ∅ p rows (empty_subset _) ?_ search_checked
  intro q hq
  apply h q
  simpa [rows, L14.witness, row] using hq

private def load (s : Finset L14.Edge) (n : L14.Edge → ℕ) (i : Fin 14) : ℕ :=
  ∑ p ∈ s, if i ∈ p then n p else 0

private theorem row_load (s : Finset L14.Edge) (n : L14.Edge → ℕ) (f : Fin 14) :
    (∑ i ∈ row f, load s n i) = ∑ p ∈ s, (p ∩ row f).card * n p := by
  unfold load
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [inter_comm, ← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, Nat.cast_id]

private theorem row_remainder (s : Finset L14.Edge) (n : L14.Edge → ℕ) (k : ℕ)
    (h : ∀ p ∈ s, ∀ q ∈ L14.witness, (p ∩ q).Nonempty)
    (hc : ∀ i, load s n i ≤ k) (f : Fin 14) (hf : f ∈ good) :
    (4 * k - ∑ p ∈ s, n p) % 3 ≤
      (∑ i ∈ row f, (k - load s n i)) + ∑ p ∈ s, residue p f * n p := by
  have hslack : (∑ i ∈ row f, (k - load s n i)) + (∑ i ∈ row f, load s n i) = 4 * k := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ row f, k := sum_congr rfl (fun i _ => Nat.sub_add_cancel (hc i))
      _ = _ := by rw [sum_const, nsmul_eq_mul, row_card f hf, Nat.cast_id]
  have hsplit : (∑ i ∈ row f, load s n i) =
      (∑ p ∈ s, n p) + ∑ p ∈ s, ((p ∩ row f).card - 1) * n p := by
    rw [row_load, ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have hhit := h p hp (row f) (mem_image_of_mem row (mem_univ f))
    have hpos := card_pos.mpr hhit
    have hcard : (p ∩ row f).card = 1 + ((p ∩ row f).card - 1) := by omega
    calc
      _ = (1 + ((p ∩ row f).card - 1)) * n p := congrArg (fun a => a * n p) hcard
      _ = _ := by rw [add_mul, one_mul]
  have hmod : (∑ p ∈ s, ((p ∩ row f).card - 1) * n p) =
      (∑ p ∈ s, residue p f * n p) +
      3 * ∑ p ∈ s, (((p ∩ row f).card - 1) / 3) * n p := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    rw [← mul_assoc, ← add_mul, residue]
    exact congrArg (fun a => a * n p) (Nat.mod_add_div ((p ∩ row f).card - 1) 3).symm
  omega

private theorem sum_slack (s : Finset L14.Edge) (n : L14.Edge → ℕ) (k : ℕ) :
    (∑ f ∈ good, ∑ i ∈ row f, (k - load s n i)) =
      ∑ i : Fin 14, degree i * (k - load s n i) := by
  simp only [degree, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [← sum_filter]
  simp

private theorem sum_price (s : Finset L14.Edge) (n : L14.Edge → ℕ) :
    (∑ p ∈ s, Mills017.edgePrice p * n p) =
      ∑ i : Fin 14, Mills017.vertexPrice i * load s n i := by
  simp only [Mills017.edgePrice, load, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← sum_filter, sum_mul]
  simp

/-- The exact modular pricing inequality for any integer multiset meeting every Barker row. -/
theorem price_residual (s : Finset L14.Edge) (n : L14.Edge → ℕ) (k : ℕ)
    (h : ∀ p ∈ s, ∀ q ∈ L14.witness, (p ∩ q).Nonempty)
    (hc : ∀ i : Fin 14, (∑ p ∈ s, if i ∈ p then n p else 0) ≤ k) :
    21 * (∑ p ∈ s, n p) + 9 * ((4 * k - (∑ p ∈ s, n p)) % 3) ≤ 69 * k := by
  change ∀ i, load s n i ≤ k at hc
  let m := ∑ p ∈ s, n p
  let r := (4 * k - m) % 3
  have hr : 9 * r ≤
      (∑ i : Fin 14, degree i * (k - load s n i)) +
      ∑ p ∈ s, (∑ f ∈ good, residue p f) * n p := by
    calc
      9 * r = ∑ _ ∈ good, r := by rw [sum_const, nsmul_eq_mul, good_card, Nat.cast_id]
      _ ≤ ∑ f ∈ good, ((∑ i ∈ row f, (k - load s n i)) +
          ∑ p ∈ s, residue p f * n p) :=
            sum_le_sum (fun f hf => row_remainder s n k h hc f hf)
      _ = _ := by rw [sum_add_distrib, sum_slack, sum_comm (s := good)]
                  simp only [sum_mul]
  have he : (∑ p ∈ s, (21 + ∑ f ∈ good, residue p f) * n p) ≤
      ∑ p ∈ s, Mills017.edgePrice p * n p :=
    sum_le_sum (fun p hp => Nat.mul_le_mul_right (n p) (compatible_charge p (h p hp)))
  simp only [add_mul, sum_add_distrib, ← mul_sum, sum_price] at he
  have hv : (∑ i : Fin 14, degree i * (k - load s n i)) ≤
      ∑ i : Fin 14, Mills017.vertexPrice i * (k - load s n i) :=
    sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (degree_le i))
  have ht : (∑ i : Fin 14, Mills017.vertexPrice i * (k - load s n i)) +
      (∑ i : Fin 14, Mills017.vertexPrice i * load s n i) = 69 * k := by
    rw [← sum_add_distrib]
    simp only [← mul_add, Nat.sub_add_cancel (hc _), ← sum_mul, Mills017.price_mass]
  change 21 * m + 9 * r ≤ 69 * k
  change 21 * m + _ ≤ _ at he
  omega

end Mills018
