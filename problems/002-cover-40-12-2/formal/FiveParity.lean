import Incidence

namespace CoverForty.Incidence
open Finset

/-- Five rank-four rows cannot have even multiplicity at every coordinate.
Every physical point would have at least six counted intersections with the
five rows, and a marked point has at least eight. The 240 available slots
already equal six per point. -/
theorem no_even_five_rows {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (p : Fin 5 → Point) (rk : ∀ j, rank B (p j) = 4)
    (even : ∀ i : Block, 2 ∣ (univ.filter (fun j : Fin 5 => i ∈ row B (p j))).card) : False := by
  let count (x : Point) := ∑ j, hits B x (p j)
  have countEq (x : Point) : count x =
      ∑ i ∈ row B x, (univ.filter (fun j : Fin 5 => i ∈ row B (p j))).card := by
    have part (j : Fin 5) : hits B x (p j) =
        ∑ i ∈ row B x, if i ∈ row B (p j) then 1 else 0 := by
      rw [← sum_filter]
      simp [hits,filter_mem_eq_inter]
    unfold count
    simp_rw [part]
    rw [sum_comm]
    simp
  have atLeast (x : Point) : 6 ≤ count x := by
    have pos := sum_le_sum (s := (univ : Finset (Fin 5))) (fun j _ => Nat.succ_le_of_lt (positive_hits cov x (p j)))
    change (∑ j : Fin 5, 1) ≤ count x at pos
    simp at pos
    have div : 2 ∣ count x := countEq x ▸ dvd_sum (fun i _ => even i)
    omega
  have marked : 6 < count (p 0) := by
    have pri := sum_le_sum (s := (univ : Finset (Fin 5)).erase 0)
      (fun j _ => Nat.succ_le_of_lt (positive_hits cov (p 0) (p j)))
    change (∑ _ ∈ (univ : Finset (Fin 5)).erase 0, 1) ≤ _ at pri
    have num : ((univ : Finset (Fin 5)).erase 0).card = 4 := by decide
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,num] at pri
    have diag : hits B (p 0) (p 0) = 4 := by simpa [hits,rank] using rk 0
    unfold count
    rw [← sum_erase_add _ _ (mem_univ (0 : Fin 5)),diag]
    omega
  have lower := sum_lt_sum (s := (univ : Finset Point)) (fun x _ => atLeast x)
    ⟨p 0,mem_univ _,marked⟩
  have upper (j : Fin 5) : ∑ x, hits B x (p j) ≤ 48 := by
    have swap (x : Point) : hits B x (p j) = hits B (p j) x := by simp [hits,inter_comm]
    simp_rw [swap]
    rw [sum_hits]
    have cost := sum_le_sum (s := row B (p j)) (fun i _ => cap i)
    have card : (row B (p j)).card = 4 := rk j
    simpa [card] using cost
  have total := sum_le_sum (s := (univ : Finset (Fin 5))) (fun j _ => upper j)
  simp only [count] at lower
  rw [sum_comm] at lower
  simp at lower total
  omega

#print axioms no_even_five_rows
end CoverForty.Incidence
