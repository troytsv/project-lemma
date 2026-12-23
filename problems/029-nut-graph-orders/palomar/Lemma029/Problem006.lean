module

public import Lemma029.Spectrum
public import Lemma029.Specification

@[expose] public section

namespace Nut19
open scoped Matrix

theorem family (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) : ExistsNutOfOrder (19*n) := by
  let _ : NeZero n := ⟨by omega⟩
  apply existsNut19_of_mulVec hn (A := adjacency) (fun _ _ => rfl) profile profile_nonzero
  intro f
  rw [← kernel_shape hn ho f]
  constructor
  · intro h v
    have := congrFun h v
    simpa only [matrix_mass,Pi.zero_apply] using this
  · intro h
    funext v
    exact (matrix_mass f v).trans (h v)

def publishedOrders : List ℕ := [4313,5377,9101,9557,11153,11761,23237,42617,45581,69521,72257,81377,110333,114817,145217]

theorem listed_orders : ∀ m ∈ publishedOrders, ExistsNutOfOrder m := by
  have h : publishedOrders.all (fun m => decide (m % 19 = 0 ∧ 3 ≤ m / 19 ∧ Odd (m / 19))) = true := by decide +kernel
  intro m hm
  have ok := List.all_eq_true.mp h m hm
  simp only [decide_eq_true_eq] at ok
  obtain ⟨hdiv,hn,ho⟩ := ok
  have eq : 19*(m/19) = m := by omega
  exact eq ▸ family (m/19) hn ho

end Nut19
