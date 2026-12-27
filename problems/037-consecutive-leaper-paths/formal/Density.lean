module

public import Physical
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

namespace Thin
open Filter Topology

/-- Supremum of visit counts in ℕ, hence zero if no tour exists. -/
noncomputable def longest (P : ℕ → Prop) : ℕ := sSup {m | P m}

noncomputable def lengthOpen (r n : ℕ) := longest (OpenAt r (3*r+1) n)
noncomputable def lengthClosed (r n : ℕ) := longest (ClosedAt r (3*r+1) n)

theorem maximum {P : ℕ → Prop} {b lo : ℕ} (p : P lo) (h : ∀ m, P m → m ≤ b) :
    P (longest P) ∧ lo ≤ longest P ∧ longest P ≤ b := by
  have member : lo ∈ {m | P m} := p
  have nonempty : {m | P m}.Nonempty := ⟨lo,member⟩
  have upper : BddAbove {m | P m} := ⟨b,fun m hm => h m hm⟩
  exact ⟨Nat.sSup_mem nonempty upper,le_csSup upper member,csSup_le nonempty h⟩

/-- A bound on the error at every width where one tile fits. -/
theorem length_bounds {r n : ℕ} (hr : 3 ≤ r) (hn : 4*r+2 ≤ n) :
    OpenAt r (3*r+1) n (lengthOpen r n) ∧
    ClosedAt r (3*r+1) n (lengthClosed r n) ∧
    lengthOpen r n ≤ 2*(r+1)*n ∧ lengthClosed r n + 2 ≤ 2*(r+1)*n ∧
    2*(r+1)*n ≤ lengthOpen r n + 2*(r+1)*(n%(4*r+2)) ∧
    2*(r+1)*n ≤ lengthClosed r n + 2*(r+1)*(n%(4*r+2)) + 2 := by
  have pn : 0 < n := by omega
  obtain ⟨p,c⟩ := fill hr (n/(4*r+2)) (Nat.div_pos hn (by omega)) (Nat.mul_div_le n _)
  obtain ⟨po,pl,pu⟩ := maximum p (fun _ => open_bound hr pn)
  obtain ⟨co,cl,_⟩ := maximum c (b:=2*(r+1)*n) (fun _ h => by
    have := closed_bound hr pn h
    omega)
  have cu := closed_bound hr pn co
  have h := congrArg (fun s => 2*(r+1)*s) (Nat.div_add_mod n (4*r+2))
  rw [Nat.mul_add] at h
  exact ⟨po,co,pu,cu,by unfold lengthOpen; omega,by unfold lengthClosed; omega⟩

theorem ratio_limit (s h K : ℕ) (hh : 0 < h) (f : ℕ → ℕ)
    (bounds : ∀ᶠ n in atTop, f n ≤ s*n ∧ s*n ≤ f n + K) :
    Tendsto (fun n : ℕ => (f n : ℝ)/↑(h*n)) atTop (𝓝 ((s : ℝ)/h)) := by
  have grow : Tendsto (fun n : ℕ => ((h*n : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨N,hN⟩ := exists_nat_gt b
    filter_upwards [eventually_ge_atTop N] with n hn
    have z := Nat.mul_le_mul_right n hh
    rw [Nat.one_mul] at z
    exact hN.le.trans (Nat.cast_le.mpr (hn.trans z))
  have lower : Tendsto (fun n : ℕ => (s : ℝ)/h - (K : ℝ)/↑(h*n)) atTop (𝓝 ((s : ℝ)/h)) := by
    have err : Tendsto (fun n : ℕ => (K : ℝ)/↑(h*n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop grow
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(s : ℝ)/h)).sub err
  have equal (n : ℕ) (hn : 0 < n) : (s : ℝ)/h = ((s*n : ℕ) : ℝ)/↑(h*n) := by
    rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (Nat.cast_pos.mpr hn).ne']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [bounds,eventually_ge_atTop 1] with n b hn
    rw [equal n hn,← sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sub_le_iff_le_add.mpr
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr b.2
  filter_upwards [bounds,eventually_ge_atTop 1] with n b hn
  rw [equal n hn]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr b.1) (Nat.cast_nonneg _)

/-- Both limits run over all positive widths for each fixed step. -/
theorem densities (r : ℕ) (hr : 3 ≤ r) :
    Tendsto (fun n : ℕ => (lengthOpen r n : ℝ)/↑((3*r+1)*n)) atTop
      (𝓝 (((2*(r+1) : ℕ) : ℝ)/↑(3*r+1))) ∧
    Tendsto (fun n : ℕ => (lengthClosed r n : ℝ)/↑((3*r+1)*n)) atTop
      (𝓝 (((2*(r+1) : ℕ) : ℝ)/↑(3*r+1))) := by
  have uniform (n : ℕ) : 2*(r+1)*(n%(4*r+2)) ≤ 2*(r+1)*(4*r+1) :=
    Nat.mul_le_mul_left _ (by have := Nat.mod_lt n (show 0<4*r+2 by omega); omega)
  constructor
  · apply ratio_limit _ _ (2*(r+1)*(4*r+1)) (by omega)
    filter_upwards [eventually_ge_atTop (4*r+2)] with n hn
    obtain ⟨_,_,lu,_,ll,_⟩ := length_bounds hr hn
    exact ⟨lu,ll.trans (Nat.add_le_add_left (uniform n) _)⟩
  apply ratio_limit _ _ (2*(r+1)*(4*r+1)+2) (by omega)
  filter_upwards [eventually_ge_atTop (4*r+2)] with n hn
  obtain ⟨_,_,_,cu,_,cl⟩ := length_bounds hr hn
  have := uniform n
  omega

end Thin
