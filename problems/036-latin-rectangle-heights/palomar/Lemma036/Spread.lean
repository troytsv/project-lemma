module

public import Lemma036.Bands

@[expose] public section

open Finset
namespace LatinGrid
variable {m : ℕ} [NeZero m]

/-- Within one interval, the largest and smallest class counts differ by at most one. -/
theorem interval_diam {a b d r s : ℕ} (hab : a ≤ b) (hb : b ≤ m)
    (hr : r < d) (hs : s < d) :
    #(slice (band m a b) d r) ≤ #(slice (band m a b) d s) + 1 := by
  by_contra! hx
  have hp : 0 < d := by omega
  have hr' := interval_remainders hab hb hr
  have hs' := interval_remainders hab hb hs
  have hk := Nat.mul_le_mul_left d hx
  rw [Nat.mul_succ, Nat.mul_succ] at hk
  have ha := Nat.mod_lt (a+(d-1-r)) hp
  have hb' := Nat.mod_lt (b+(d-1-s)) hp
  omega

theorem dev_diam {S : Finset (ZMod m)} (hS : TwoBands S) {d r s : ℕ}
    (hd : d ∣ m) (hr : r < d) (hs : s < d) : dev S d r ≤ dev S d s + 2 := by
  obtain ⟨a,b,c,e,hab,hbc,hce,hem,rfl⟩ := hS
  have h : Disjoint (band m a b) (band m c e) := by
    rw [disjoint_left]
    simp only [band, mem_filter, mem_univ, true_and]
    omega
  have aux {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
      dev (band m i j) d r ≤ dev (band m i j) d s + 1 := by
    have he : (#(slice (band m i j) d r) : ℚ) ≤ #(slice (band m i j) d s) + (1 : ℚ) :=
      by exact_mod_cast interval_diam hij hj hr hs
    rw [dev_eq _ hd hr, dev_eq _ hd hs]
    linarith
  rw [dev_add h hd hr,dev_add h hd hs]
  linarith [aux hab (hbc.trans (hce.trans hem)), aux hce hem]

theorem sum_dev (S : Finset (ZMod m)) {d : ℕ} (hp : 0 < d) :
    ∑ r ∈ range d, dev S d r = 0 := by
  unfold dev slice
  rw [sum_fiberwise_of_maps_to (g := fun x : ZMod m => x.val % d)
    (fun x _ => mem_range.mpr (Nat.mod_lt _ hp)), sum_centered]

/-- Popoviciu with diameter two. Center the range, then drop the squared bias. -/
theorem dev_energy {S : Finset (ZMod m)} (hS : TwoBands S) {d : ℕ} (hd : d ∣ m) :
    ∑ r ∈ range d, (dev S d r)^2 ≤ d := by
  have hp := Nat.pos_of_dvd_of_pos hd (NeZero.pos m)
  obtain ⟨s,hs,hmin⟩ := exists_min_image (range d) (dev S d) ⟨0,mem_range.mpr hp⟩
  let c := dev S d s + 1
  have aux : ∑ r ∈ range d, ((dev S d r)^2 - (2*c)*dev S d r + c^2) ≤
      ∑ _ ∈ range d, (1 : ℚ) := by
    apply sum_le_sum
    intro r hr
    have hie := dev_diam hS hd (mem_range.mp hr) (mem_range.mp hs)
    have hle := hmin r hr
    have u : 0 ≤ (1 + c - dev S d r) * (1 + dev S d r - c) :=
      mul_nonneg (by unfold c; linarith) (by unfold c; linarith)
    linarith
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_dev S hp,
    sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul] at aux
  have hc : 0 ≤ (d:ℚ)*c^2 := by positivity
  linarith

end LatinGrid

