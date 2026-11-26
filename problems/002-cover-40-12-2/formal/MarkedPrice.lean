import SixPackingLeaf

/-! Cardinality bounds for a marked search with scarce incidence excess. -/
namespace CoverForty.SixPacking
open Finset Incidence SmallCore
open FivePacking (support)

/-- A selection of distinct candidates with total cost at most b pays at
least t per member after crediting every candidate whose cost is below t. -/
theorem threshold_price {α : Type*} [DecidableEq α] {U V : Finset α} (sub : U ⊆ V)
    (cost : α → ℕ) (t b : ℕ) (budget : ∑ u ∈ U, cost u ≤ b) :
    U.card * t ≤ b + ∑ v ∈ V, (t - cost v) := by
  calc U.card * t = ∑ _ ∈ U, t := by simp
       _ ≤ ∑ u ∈ U, (cost u + (t - cost u)) := sum_le_sum (fun u _ => by omega)
       _ = _ := sum_add_distrib
       _ ≤ _ := Nat.add_le_add budget (sum_le_sum_of_subset sub)

/-- Every protected row pays the excess cost of each future singleton.
Thresholds 1, 2 and 3 give the clean-row and cheapest-completion tests used
by the marked probes. The inequality holds for the full physical population. -/
theorem state_price {d : ℕ} {codes : Fin d → ℕ} {target : ℕ} {chosen live : List ℕ}
    (state : State codes target chosen live) (T : Mask)
    (protectedRow : T ∈ base codes + (support chosen).val) (t : ℕ) :
    (target - (support chosen).card) * t ≤
      protectedRoom (base codes + (support chosen).val) T +
        ∑ S ∈ support live, (t - rowExcess T S) := by
  classical
  obtain ⟨F,real,inside,domain,goal⟩ := state
  let C := support chosen
  let U := F \ C
  have sub : U ⊆ support live := by
    intro x hx
    exact (mem_union.mp (domain (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
  have rows : T ∈ (base codes + F.val).toFinset := Multiset.mem_toFinset.mpr
    (Multiset.mem_of_le (add_le_add_right (val_le_iff.mpr inside) _) protectedRow)
  have total := (realized_good codes real).1 T rows
  have cut : (∑ S ∈ U, rowExcess T S) + (∑ S ∈ C, rowExcess T S) = ∑ S ∈ F, rowExcess T S :=
    sum_sdiff inside
  have cost (H : Finset Mask) : prefixCharge (base codes + H.val) T =
      prefixCharge (base codes) T + ∑ S ∈ H, rowExcess T S := by
    simp only [prefixCharge,Multiset.map_add,Multiset.sum_add,Finset.sum]
  rw [cost] at total
  have room : ∑ S ∈ U, rowExcess T S ≤ protectedRoom (base codes + C.val) T := by
    rw [protectedRoom,cost]
    omega
  have result := threshold_price sub (rowExcess T) t _ room
  have card : U.card + C.card = F.card := card_sdiff_add_card_eq_card inside
  exact (Nat.mul_le_mul_right t (show target - C.card ≤ U.card by omega)).trans result

#print axioms state_price
end CoverForty.SixPacking
