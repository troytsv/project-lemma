import Joint

open Finset
namespace LatinGrid
variable {k n q s : ℕ}

/-- The same thresholds give the exact row sizes, symbol capacities,
movement bound and old-order signed cost before edge coloring. -/
theorem Strip.assignment (g : Strip n (width q s)) (P : Layout k n) (sp : Sparse s P)
    (hs : 0 < s) (hn : n ≤ s^2) (hq : 2 ≤ q) (hk : 2 ≤ k)
    (h : q*k ≤ (q-1)*(n-1)) :
    ∃ ω : Fin k → Coin (width q s),
      (∀ (d : g.Idx) (i : Fin k),
        (univ.filter fun x => g.land (ω i) (P i x) = d).card = g.len d) ∧
      (∀ (d : g.Idx) (x : Fin n),
        (univ.filter fun i => g.land (ω i) (P i x) = d).card ≤ g.len d) ∧
      (∀ i x, |g.center (g.land (ω i) (P i x)) - ((P i x).val:ℚ)| ≤ 2*(width q s:ℚ)) ∧
      bill P (g.shifts P ω) ≤ 4*(n:ℚ)^2*s*width q s + 24*k*n*(width q s:ℚ)^2 := by
  have hw := g.pos
  have hkn := room_rows hq hk h
  have hp : 0 < n := by omega
  have hks := hkn.le.trans hn
  have : NeZero (2 * width q s) := ⟨ne_of_gt (Nat.mul_pos (by decide) hw)⟩
  obtain ⟨ω,hω,hshift⟩ := choose_light (fun ω => bill P (g.shifts P ω))
    (fun _ => bill_nonneg _ _) (by positivity :
      0 < 2*(n:ℚ)^2*s*width q s + 12*k*n*(width q s:ℚ)^2)
    (g.summed_shift P hs hks) (g.capacity_risk P sp hs hn hq hk h)
  refine ⟨ω, fun d i => g.assign_card d (ω i) (P i), g.capacity P ω hω,
    fun i x => g.shift_bound (P i x) (ω i), ?_⟩
  linarith only [hshift]

end LatinGrid
