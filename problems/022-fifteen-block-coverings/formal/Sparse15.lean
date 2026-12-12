import High15
import Small15
import FourQ15
import Three15

open Finset
namespace Stars15.Model

variable (z : Model)

/-- At three high edges the only possible ranks are 5,5,5 and 5,5,6.
At four high edges the loads are tight. A nonquint forces the deficit
down to 53/8 or less, leaving the all-quint boundary to four_quints. -/
theorem no_eleven (t : z.F.card = 11) (pos : ∀ p ∈ z.s, 0 < z.w p)
    (bound : z.s.card ≤ 15) (full : z.s.card = 15 → ∀ x, load z.s z.w x = 24) : False := by
  have acc := z.accounting
  norm_num [t] at acc
  have b := z.balance
  have pn := z.P_nonneg
  have dn := z.delta_nonneg
  have dd := z.d_nonneg
  have sn := z.S_nonneg
  have sz := z.sizes
  have rc := z.ranks_card
  have minq : 2 ≤ z.Q.card := by
    by_contra! fail
    have low := z.upper_const 1 (by omega)
    norm_num at low
    linarith
  have ming : 3 ≤ z.G.card := by
    by_contra! fail
    have cnt : (z.G.card:ℝ) ≤ 2 := by exact_mod_cast (show z.G.card ≤ 2 by omega)
    linarith [z.high_count]
  have cap : z.D z.F + z.S ≤ 10 := by linarith
  by_cases three : z.G.card = 3
  · have big : 24 < z.H := by linarith
    have out := z.outside_five (by linarith)
    by_cases zero : z.N.card = 0
    · obtain ⟨prem,_,sum⟩ := z.all_quints zero
      have bd := z.upper_const 3 (by omega)
      norm_num at bd
      exact z.three_outside t three big cap (by omega) (by linarith) (Or.inl (by omega)) out
    have q2 : z.Q.card = 2 := by omega
    obtain ⟨q,hq,r,_,p,m,sum⟩ := z.mixed (by omega)
    norm_num [q2] at m sum
    have c : 13/2 + z.D z.F ≤ z.w q := by linarith
    have qw := z.hw q (z.high_in hq)
    have sext : q.card = 6 := by
      by_contra! fail
      have ge : (7:ℝ) ≤ q.card := by exact_mod_cast (show 7 ≤ q.card by omega)
      have pc : 2*z.w q ≤ z.P := by
        rw [p]
        exact mul_le_mul_of_nonneg_right (by linarith) qw
      linarith
    norm_num [sext] at p
    exact z.three_outside t three big cap (by omega) (by linarith) (Or.inr (by linarith)) out
  have h : z.G.card = 4 := by omega
  have tight := full (by omega)
  have zS := z.total_tight tight
  by_cases zero : z.N.card = 0
  · obtain ⟨prem,quints,_⟩ := z.all_quints zero
    have eq : z.H = 36-4*z.delta := by linarith
    exact z.four_quints t h quints tight (z.high_cover tight (by linarith)) z.delta dn eq
      (fun p hp => z.quint_cap p hp (quints p hp)) z.four_cap z.edge_charge pos
  have low := z.upper_const 3 (by omega)
  norm_num at low
  exact z.small_eleven t tight (by linarith)

/-- The fully supported sparse endpoint, including mass exactly 81.
The cardinality and full-load conditions concern the original edges
after discarding any auxiliary columns. -/
theorem sparse_le_nine (pos : ∀ p ∈ z.s, 0 < z.w p)
    (bound : z.s.card ≤ 15)
    (tight : z.s.card = 15 → ∀ x, load z.s z.w x = 24) : z.F.card ≤ 9 := by
  have a := z.no_ten fun p hp => pos p (z.in_s hp)
  have b : z.F.card ≠ 11 := fun h => z.no_eleven h pos bound tight
  by_contra! h
  exact z.high_cases (by omega) bound tight

end Stars15.Model

namespace Stars15

/-- Literal version independent of Model, in the 81/24 normalization. -/
theorem sparse_real (s : Finset (Finset (Fin 15))) (w : Finset (Fin 15) → ℝ)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (hw : ∀ p ∈ s, 0 < w p)
    (hm : 81 ≤ ∑ p ∈ s, w p)
    (hc : ∀ x, (∑ p ∈ s with x ∈ p, w p) ≤ 24)
    (hs : s.card ≤ 15)
    (ht : s.card = 15 → ∀ x, (∑ p ∈ s with x ∈ p, w p) = 24) :
    (s.filter (fun p => p.card = 4)).card ≤ 9 := by
  let z : Model := ⟨s,w,hi,fun p hp => (hw p hp).le,hm,hc⟩
  exact z.sparse_le_nine hw hs ht

end Stars15
