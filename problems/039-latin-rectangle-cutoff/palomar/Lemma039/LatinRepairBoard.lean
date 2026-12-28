module

public import Lemma039.LatinRepairMove

@[expose] public section

/-! A direct transformation, first for position permutations and then for
rows displayed in physical column order. No distribution on the raw rows. -/
open Finset LatinGrid LatinRectangle
namespace LatinRepair
variable {k n q s t : ℕ}

/-- The width is controlled by a capacity allowance and a union estimate.
Only the sum of the signed shifts uses the independent parameter t. -/
theorem repair (P : Layout k n) (hc : Capacity P q s) (hq : 2 ≤ q)
    (hs : 0 < s) (hw : 4*width q s ≤ n) (hn : n ≤ 2^(6*s-1))
    (ht : 0 < t) (hk : k ≤ t^2) :
    ∃ R : Rectangle k n, Good P R t (width q s) := by
  let g := Strip.make (width_pos hq hs) hw
  exact paint g P (height P hc hq hs hw) ht hk
    ((risk g P hc hq hs).trans (risk_budget hs hn))

/-- An affine bound on every half-open interval suffices. No condition
that ρ coincide with the average density, and no distinct-column input. -/
theorem repair_intervals (P : Layout k n) {ρ E : ℚ}
    (h : ∀ (x : Fin n) (a b : ℕ), a ≤ b → b ≤ n →
      window P x a b ≤ ρ*((b:ℚ)-a) + E)
    (hd : (q:ℚ)*ρ ≤ q-1) (he : 3*E ≤ 131072*(q:ℚ)*s)
    (hq : 2 ≤ q) (hs : 0 < s) (hw : 4*width q s ≤ n) (hn : n ≤ 2^(6*s-1))
    (ht : 0 < t) (hk : k ≤ t^2) :
    ∃ R : Rectangle k n, Good P R t (width q s) :=
  repair P (of_window P h hd he) hq hs hw hn ht hk

/-- Direct form for use with (11) and (12), allowing a fourth-root scale.
The height requirement follows from the full interval in (12). -/
theorem fourth_root (P : Layout k n) {ρ E : ℚ}
    (h : ∀ (x : Fin n) (a b : ℕ), a ≤ b → b ≤ n →
      window P x a b ≤ ρ*((b:ℚ)-a) + E)
    (hd : (q:ℚ)*ρ ≤ q-1) (he : 3*E ≤ 131072*(q:ℚ)*s)
    (hq : 2 ≤ q) (hs : 0 < s) (hw : 4*width q s ≤ n) (hn : n ≤ s^4) :
    ∃ R : Rectangle k n, (∀ i x, |((R.pos i x).val:ℚ)-(P i x).val| < 2*width q s) ∧
      imbalance R ≤ raw P + 160*(k:ℚ)*n*(width q s:ℚ)^2 + 6*(n:ℚ)^2*s^2*width q s := by
  have hc := of_window P h hd he
  have hk : k ≤ (s^2)^2 := by
    rw [← pow_mul]
    exact (height P hc hq hs hw).le.trans hn
  obtain ⟨R,hm,_,hc'⟩ := repair P hc hq hs hw (power_budget hs hn)
    (by positivity : 0 < s^2) hk
  unfold cost at hc'
  push_cast at hc'
  exact ⟨R, hm, by linarith only [(abs_le.mp hc').2]⟩

/-- Raw input E and output F are read as symbol in row i at column c.
Their inverse permutations give the columns entering the distance sums. -/
theorem entries (E : Fin k → Equiv.Perm (Fin n))
    (hc : Capacity (fun i => (E i).symm) q s) (hq : 2 ≤ q)
    (hs : 0 < s) (hw : 4*width q s ≤ n) (hn : n ≤ 2^(6*s-1))
    (ht : 0 < t) (hk : k ≤ t^2) :
    ∃ F : Fin k → Equiv.Perm (Fin n),
      (∀ c, Function.Injective (fun i => F i c)) ∧
      (∀ i x, |(((F i).symm x).val:ℚ)-((E i).symm x).val| < 2*width q s) ∧
      |raw (fun i => (F i).symm) - raw (fun i => (E i).symm)| ≤ cost k n t (width q s) := by
  obtain ⟨R,hm,_,hsco⟩ := repair _ hc hq hs hw hn ht hk
  refine ⟨fun i => (R.pos i).symm, ?_, hm, hsco⟩
  intro c i j hij
  apply R.distinctColumns ((R.pos i).symm c)
  change R.pos i ((R.pos i).symm c) = R.pos j ((R.pos i).symm c)
  change (R.pos i).symm c = (R.pos j).symm c at hij
  rw [Equiv.apply_symm_apply, hij, Equiv.apply_symm_apply]

end LatinRepair
